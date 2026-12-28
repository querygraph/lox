//! Deterministic native inputs for the project's C++ test programs.
//! BigUint and Lean supply the expected results independently of PluPlu.
use num_bigint::BigUint as N;
use num_integer::Integer;
use std::fmt::Write;

struct Generator(u64);
impl Generator {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn choose(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
    fn number(&mut self, bits: usize) -> N {
        if bits == 0 {
            return N::ZERO;
        }
        match self.choose(6) {
            0 => power(bits),
            1 => power(bits) - 1u8,
            2 => power(self.choose(bits)) + power(self.choose(bits)),
            _ => {
                let bytes = (0..bits.div_ceil(64))
                    .flat_map(|_| self.next().to_le_bytes())
                    .collect::<Vec<_>>();
                N::from_bytes_le(&bytes) & (power(bits) - 1u8)
            }
        }
    }
    fn level(&mut self, depth: usize) -> String {
        const TOKENS: [&str; 15] = [
            "z", "pu", "pv", "pw", "pa", "pu_1", "pu_2", "pb.c", "pu.1", "pu.2", "pa.10", "pa.9",
            "pa.b.c", "p3", "pv.x",
        ];
        if depth == 0 || self.choose(5) == 0 {
            return TOKENS[self.choose(TOKENS.len())].into();
        }
        let a = self.level(depth - 1);
        match self.choose(4) {
            0 => format!("s {a}"),
            1 => format!("i {a} {}", self.level(depth - 1)),
            _ => format!("m {a} {}", self.level(depth - 1)),
        }
    }
}

fn power(n: usize) -> N {
    N::from(1u8) << n
}

pub fn bignums() -> String {
    let mut rng = Generator(0x4c55582046544c43);
    let mut text = String::new();
    let sizes = [
        0, 1, 7, 31, 32, 63, 64, 65, 127, 128, 129, 191, 256, 640, 1900, 2048, 4097, 9000, 20000,
    ];
    for n in 0..2500 {
        let size = sizes[rng.choose(sizes.len())];
        let a = rng.number(size);
        let size = sizes[rng.choose(sizes.len())];
        let b = rng.number(size);
        let (op, x) = match n % 9 {
            0 => ("add", &a + &b),
            1 => ("sub", if a < b { N::ZERO } else { &a - &b }),
            2 => ("mul", &a * &b),
            3 => ("div", if b == N::ZERO { N::ZERO } else { &a / &b }),
            4 => ("mod", if b == N::ZERO { a.clone() } else { &a % &b }),
            5 => ("gcd", a.gcd(&b)),
            6 => ("and", &a & &b),
            7 => ("or", &a | &b),
            _ => ("xor", &a ^ &b),
        };
        writeln!(text, "{op} {a} {b} {x}").unwrap();
    }
    for _ in 0..300 {
        let size = sizes[rng.choose(14)];
        let a = rng.number(size);
        let k = rng.choose(5000);
        let e = rng.choose(40) as u32;
        writeln!(
            text,
            "pow {a} {e} {}\nshl {a} {k} {}\nshr {a} {k} {}",
            a.pow(e),
            &a << k,
            &a >> k
        )
        .unwrap();
    }
    for bits in [0, 64, 65, 127, 128, 129, 1089] {
        let a = power(bits) - 1u8;
        for k in [0u64, 1, 31, 32, 63, 64, 65, bits as u64, 1 << 32, u64::MAX] {
            for mask in [N::ZERO, N::from(u64::MAX), power(256) / 3u8, power(1100)] {
                let expected = if k >= a.bits() {
                    N::ZERO
                } else {
                    (&a >> k) & &mask
                };
                writeln!(text, "shr_and {a} {mask} {expected} {k}").unwrap();
            }
        }
    }
    for gap in [577, 640, 781] {
        let column = (0..20).map(|j| power(j * gap)).sum::<N>();
        for k in [1usize, 64, 129] {
            for mask in [column.clone(), &column * 3u8] {
                for a in [power(gap * 20) - 1u8, power(gap * 15) / 7u8, power(k)] {
                    for width in [gap - 1, gap, gap + 1] {
                        let b = power(width) - 1u8;
                        let expected = ((&a >> k) & &mask) * &b;
                        writeln!(text, "shr_mul {a} {mask} {expected} {k} {b}").unwrap();
                    }
                }
            }
        }
    }
    for width in [65, 127, 128, 129, 511, 512, 513, 1801] {
        let b = power(width) - 1u8;
        for gap in [width - 1, width, width + 1] {
            for start in [0, 1, 63] {
                let column = (0..10).map(|j| power(start + j * gap)).sum::<N>();
                for a in [column.clone(), &column | power(start + 7 * gap + 1)] {
                    writeln!(text, "mul {a} {b} {}", &a * &b).unwrap();
                }
            }
        }
    }
    for i in 0..16 {
        let a = power(1024) - 1u8;
        let b = power(64 * i);
        let c = &a / 3u8;
        writeln!(
            text,
            "add {a} {b} {}\nadd {c} {} {}",
            &a + &b,
            (&c * 2u8) | &b,
            &a + &b
        )
        .unwrap();
    }
    text
}

pub fn levels() -> String {
    let mut rng = Generator(0x506c75506c75);
    // Lean 4.38 adds a canonical comparison after normalization. The
    // first pair needs it. The second is unequal when v = 0 and u > 0.
    let mut text = String::from("m pu pv | m m pu pv i pu pv\nm pu pv | m pv i pu pv\n");
    for i in 0..5000 {
        let mut a = rng.level(4);
        if i % 3 == 0 {
            for _ in 0..(2 + rng.choose(9)) {
                a = format!("i {} {a}", rng.level(1));
            }
        }
        let b = match i % 7 {
            0 => a.clone(),
            1 => format!("m {a} {}", rng.level(2)),
            2 => format!("i {} {a}", rng.level(2)),
            3 => format!("s {a}"),
            4 => {
                if a.contains("m ") {
                    a.replacen("m ", "i ", 1)
                } else {
                    a.replacen("i ", "m ", 1)
                }
            }
            _ => rng.level(5),
        };
        if rng.choose(2) == 0 {
            writeln!(text, "{a} | {b}").unwrap();
        } else {
            writeln!(text, "{b} | {a}").unwrap();
        }
    }
    text
}
