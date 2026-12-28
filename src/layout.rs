//! Width checks and little-endian wiring used by the compiler.
//! The Rattle check removes only the //% prefix from contract lines.

//% #[total]
pub fn word(n: u8) -> bool
//% ensures { result ≡ true ↔ (n ≡ 32 ⊎ n ≡ 64) }
{
    n == 32 || n == 64
}

//% #[total]
pub fn shift_ok(width: u8, count: u64) -> bool
//% ensures { result ≡ true ↔ count < width }
{
    count < u64::from(width)
}

/// Input bit for one output position. The width is the sentinel for zero.
//% #[total]
pub fn source_bit(width: u8, count: u8, out: u8, left: bool) -> u8
//% requires { count < width }
//% requires { out < width }
//% ensures bound { result ≤ width }
//% ensures low { left ≡ true → (result < width ↔ count ≤ out) }
//% ensures high { left ≡ false → (result < width ↔ out + count < width) }
//% ensures l { left ≡ true → result < width → result + count ≡ out }
//% ensures r { left ≡ false → result < width → result ≡ out + count }
{
    if left {
        if out < count { width } else { out - count }
    } else if out >= width - count {
        width
    } else {
        out + count
    }
}
