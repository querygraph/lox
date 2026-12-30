//! Write random C++ functions within the language Lox reads. They may have
//! undefined behavior.
use lox::evaluate;

type Type = &'static str;

const TYPES: [Type; 12] = [
    "bool",
    "char",
    "signed char",
    "unsigned char",
    "short",
    "unsigned short",
    "int",
    "unsigned",
    "long",
    "unsigned long",
    "long long",
    "unsigned long long",
];

/// A declared name. A later declaration can hide it.
#[derive(Clone)]
struct Name {
    text: String,
    id: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// A variable or a parameter, whose address can be taken.
    Word,
    /// Another scalar, such as a field or a constant.
    Part,
    /// The word a pointer refers to.
    Target,
    Array(u64),
    /// A pointer to the first of several elements. A sanitizer can miss an
    /// access far outside of them, so every index is in range.
    Pointer(u64),
}

/// Something a function can read, and perhaps write.
#[derive(Clone)]
struct Place {
    name: Name,
    text: String,
    ty: Type,
    kind: Kind,
    writable: bool,
}

#[derive(Default)]
struct Writer {
    state: u64,
    number: u64,
    places: Vec<Place>,
    /// Names declared in each open block.
    blocks: Vec<Vec<String>>,
    names: usize,
    /// Text before the parenthesis, and the number of arguments.
    calls: Vec<(String, u64)>,
    loops: usize,
}

impl Writer {
    fn roll(&mut self, n: u64) -> u64 {
        self.state = evaluate::next(self.state);
        (self.state >> 16) % n
    }

    fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.roll(xs.len() as u64) as usize].clone()
    }

    fn literal(&mut self) -> String {
        let special = [
            "true",
            "false",
            "'a'",
            "'0'",
            "127",
            "128",
            "255",
            "256",
            "32767",
            "65535",
            "65536",
            "2147483647",
            "0x80000000",
            "4294967295",
            "4294967296",
            "0x7fffffffffffffff",
            "0x8000000000000000",
            "18446744073709551615ull",
        ];
        if self.roll(3) == 0 {
            return self.pick(&special).into();
        }
        let suffix = self.pick(&["", "", "", "u", "l", "ul", "ull"]);
        format!("{}{suffix}", self.roll(12))
    }

    fn visible(&self, test: impl Fn(&Place) -> bool) -> Vec<Place> {
        let hidden = |i: usize, p: &Place| {
            let mut later = self.places[i..].iter().map(|q| &q.name);
            later.any(|n| n.text == p.name.text && n.id != p.name.id)
        };
        let all = self.places.iter().enumerate();
        all.filter(|(i, p)| test(p) && !hidden(*i, p))
            .map(|(_, p)| p.clone())
            .collect()
    }

    fn at(&mut self, p: &Place, depth: u64) -> String {
        let (count, wild) = match p.kind {
            Kind::Array(n) => (n, self.roll(8) == 0),
            Kind::Pointer(n) => (n, false),
            _ => return p.text.clone(),
        };
        let index = if wild {
            self.word(depth.min(1))
        } else if self.roll(2) == 0 {
            // The mask keeps the index in range for any number of elements.
            format!("({} & {})", self.word(depth.min(1)), count - 1)
        } else {
            self.roll(count).to_string()
        };
        format!("{}[{index}]", p.text)
    }

    fn read(&mut self, depth: u64) -> String {
        let all = self.visible(|_| true);
        if all.is_empty() {
            return self.literal();
        }
        let p = self.pick(&all);
        self.at(&p, depth)
    }

    fn cast(&mut self, ty: Type, x: &str) -> String {
        match self.roll(3) {
            0 if !ty.contains(' ') => format!("{ty}({x})"),
            1 => format!("(({ty}){x})"),
            _ => format!("static_cast<{ty}>({x})"),
        }
    }

    /// An arithmetic expression that needs no parentheses around it.
    fn word(&mut self, depth: u64) -> String {
        if depth == 0 {
            return if self.roll(4) == 0 {
                self.literal()
            } else {
                self.read(0)
            };
        }
        let x = self.word(depth - 1);
        match self.roll(20) {
            0..=6 => {
                let op = self.pick(&["+", "-", "*", "&", "|", "^"]);
                format!("({x} {op} {})", self.word(depth - 1))
            }
            7 => {
                let op = self.pick(&["/", "%"]);
                let y = self.word(depth - 1);
                if self.roll(4) == 0 {
                    format!("({x} {op} {y})")
                } else {
                    format!("({x} {op} ({y} | 1))")
                }
            }
            8 => {
                let op = self.pick(&["<<", ">>"]);
                let y = self.word(depth - 1);
                if self.roll(4) == 0 {
                    format!("({x} {op} {y})")
                } else {
                    format!("({x} {op} ({y} & {}))", self.pick(&[3, 7, 31]))
                }
            }
            9..=11 => {
                let op = self.pick(&["<", ">", "<=", ">=", "==", "!=", "&&", "||"]);
                format!("({x} {op} {})", self.word(depth - 1))
            }
            12 => {
                let [y, z] = [(); 2].map(|_| self.word(depth - 1));
                format!("({x} ? {y} : {z})")
            }
            13 | 14 => format!("({}{x})", self.pick(&["-", "~", "!", "+"])),
            15 | 16 => {
                let ty = self.pick(&TYPES);
                self.cast(ty, &x)
            }
            17 | 18 if !self.calls.is_empty() => {
                let (callee, count) = self.pick(&self.calls.clone());
                let args = (0..count).map(|_| self.word(depth - 1));
                format!("{callee}({})", args.collect::<Vec<_>>().join(", "))
            }
            _ => self.read(depth - 1),
        }
    }

    fn name(&mut self, text: String) -> Name {
        self.names += 1;
        Name {
            text,
            id: self.names,
        }
    }

    /// Choose a name that the innermost block does not have yet.
    fn declare(&mut self) -> Name {
        let taken = self.blocks.last().unwrap();
        let free = ["a", "b", "c", "d", "e"].map(str::to_owned);
        let free = free.into_iter().filter(|n| !taken.contains(n));
        let mut free = free.collect::<Vec<_>>();
        if free.is_empty() {
            free.push(format!("v{}", self.names));
        }
        let text = self.pick(&free);
        self.blocks.last_mut().unwrap().push(text.clone());
        self.name(text)
    }

    fn add(&mut self, name: &Name, ty: Type, kind: Kind, writable: bool) -> &mut Place {
        self.places.push(Place {
            name: name.clone(),
            text: name.text.clone(),
            ty,
            kind,
            writable,
        });
        self.places.last_mut().unwrap()
    }

    /// Initial values for a new variable. They cannot use an outer one that
    /// it hides.
    fn values(&mut self, new: &Name, count: usize, depth: u64) -> Vec<String> {
        let kept = self.places.clone();
        self.places.retain(|p| p.name.text != new.text);
        let values = (0..count).map(|_| self.word(depth)).collect();
        self.places = kept;
        values
    }

    fn list(&mut self, new: &Name, types: &[Type]) -> String {
        let values = types.iter().zip(self.values(new, types.len(), 1));
        let values = values.map(|(ty, x)| format!("static_cast<{ty}>({x})"));
        format!("{{{}}}", values.collect::<Vec<_>>().join(", "))
    }

    fn local(&mut self) -> String {
        let ty = self.pick(&TYPES);
        let new = self.declare();
        let x = self.values(&new, 1, 2).remove(0);
        let constant = self.roll(5) == 0;
        self.add(&new, ty, Kind::Word, !constant);
        let name = new.text;
        let prefix = if constant { "const " } else { "" };
        match self.roll(4) {
            0 => format!("{prefix}{ty} {name}(({x}));\n"),
            1 => format!("{prefix}{ty} {name}{{static_cast<{ty}>({x})}};\n"),
            2 => format!("{prefix}auto {name} = static_cast<{ty}>({x});\n"),
            _ => format!("{prefix}{ty} {name} = {x};\n"),
        }
    }

    fn array(&mut self) -> String {
        let ty = self.pick(&TYPES);
        let count = 1 + self.roll(4);
        let new = self.declare();
        let given = self.roll(count + 1) as usize;
        let list = self.list(&new, &vec![ty; given]);
        self.add(&new, ty, Kind::Array(count), true);
        format!("{ty} {}[{count}] = {list};\n", new.text)
    }

    fn record(&mut self, fields: &[Type]) -> String {
        let new = self.declare();
        let list = self.list(&new, fields);
        self.members(&new, fields, true);
        let equals = self.pick(&["", " = "]);
        format!("R{} {}{equals}{list};\n", self.number, new.text)
    }

    fn members(&mut self, new: &Name, fields: &[Type], writable: bool) {
        for (i, ty) in fields.iter().enumerate() {
            self.add(new, ty, Kind::Part, writable).text = format!("{}.m{i}", new.text);
        }
    }

    /// A reference or a pointer to a variable, or a copy that looks like it.
    fn alias(&mut self) -> String {
        let new = self.declare();
        let name = &new.text;
        let all = self
            .visible(|p| !matches!(p.kind, Kind::Part | Kind::Target) && p.name.text != new.text);
        if all.is_empty() {
            self.add(&new, "int", Kind::Word, false);
            return format!("const int {name} = 1;\n");
        }
        let old = self.pick(&all);
        let (target, ty) = (&old.text, old.ty);
        let constant = !old.writable || self.roll(3) == 0;
        let prefix = if constant { "const " } else { "" };
        if let Kind::Array(n) | Kind::Pointer(n) = old.kind {
            self.add(&new, ty, Kind::Pointer(n), !constant);
            return format!("{prefix}{ty} *{name} = {target};\n");
        }
        match self.roll(4) {
            0 => {
                let ty = self.pick(&TYPES);
                self.add(&new, ty, Kind::Word, false);
                format!("const {ty} &{name} = {target};\n")
            }
            1 => {
                self.add(&new, ty, Kind::Target, !constant).text = format!("*{name}");
                format!("{prefix}{ty} *{name} = &{target};\n")
            }
            _ => {
                self.add(&new, ty, Kind::Word, !constant);
                format!("{prefix}{ty} &{name} = {target};\n")
            }
        }
    }

    /// Let a pointer refer to another variable of the same type. That one
    /// can end before the pointer does.
    fn repoint(&mut self) -> String {
        let pointers = self.visible(|p| p.kind == Kind::Target);
        let words = self.visible(|p| p.kind == Kind::Word);
        let pairs = pointers.iter().flat_map(|p| {
            let fits = |x: &&Place| x.ty == p.ty && (x.writable || !p.writable);
            let words = words.iter().filter(fits);
            words.map(|x| format!("{} = &{};\n", p.name.text, x.text))
        });
        let pairs = pairs.collect::<Vec<_>>();
        if pairs.is_empty() {
            return self.alias();
        }
        self.pick(&pairs)
    }

    /// Storage that lives for a few assignments.
    fn heap(&mut self) -> String {
        self.blocks.push(vec![]);
        let kept = self.places.len();
        let ty = self.pick(&TYPES);
        let new = self.declare();
        let name = &new.text;
        let (first, last) = if self.roll(2) == 0 {
            let x = self.values(&new, 1, 1).remove(0);
            self.add(&new, ty, Kind::Part, true).text = format!("*{name}");
            (format!("{ty} *{name} = new {ty}({x});\n"), "delete")
        } else {
            let list = self.list(&new, &[ty; 3]);
            self.add(&new, ty, Kind::Pointer(3), true);
            (format!("{ty} *{name} = new {ty}[3]{list};\n"), "delete[]")
        };
        let uses = [(); 2].map(|_| self.assignment()).concat();
        self.places.truncate(kept);
        self.blocks.pop();
        format!("{{\n{first}{uses}{last} {name};\n}}\n")
    }

    fn assignment(&mut self) -> String {
        let all = self.visible(|p| p.writable);
        if all.is_empty() {
            return self.local();
        }
        let p = self.pick(&all);
        let target = self.at(&p, 1);
        let x = self.word(2);
        match self.roll(12) {
            0..=4 => format!("{target} = {x};\n"),
            5 | 6 if p.ty != "bool" => {
                let op = self.pick(&["++", "--"]);
                if self.roll(2) == 0 {
                    format!("{op}{target};\n")
                } else if target.starts_with('*') {
                    format!("({target}){op};\n")
                } else {
                    format!("{target}{op};\n")
                }
            }
            7 => format!("{target} {} ({x} | 1);\n", self.pick(&["/=", "%="])),
            8 => format!("{target} {} ({x} & 7);\n", self.pick(&["<<=", ">>="])),
            _ => {
                let op = self.pick(&["+=", "-=", "*=", "&=", "|=", "^="]);
                format!("{target} {op} {x};\n")
            }
        }
    }

    /// The outermost block of a loop cannot declare the loop variable again.
    fn block(&mut self, depth: u64, variable: Option<&Name>) -> String {
        let taken = variable.map(|n| n.text.clone());
        self.blocks.push(taken.into_iter().collect());
        let kept = self.places.len();
        let count = 1 + self.roll(3);
        let body = (0..count).map(|_| self.statement(depth));
        let body = body.collect::<String>();
        self.places.truncate(kept);
        self.blocks.pop();
        format!("{{\n{body}}}\n")
    }

    /// The counter is not assigned to, so that most loops end.
    fn cycle(&mut self, depth: u64) -> String {
        self.blocks.push(vec![]);
        let kept = self.places.len();
        let arrays = self.visible(|p| matches!(p.kind, Kind::Array(_)));
        let form = self.roll(if arrays.is_empty() { 7 } else { 9 });
        let new = self.declare();
        let name = &new.text;
        let bound = if self.roll(3) == 0 {
            format!("({} & 3)", self.values(&new, 1, 1).remove(0))
        } else {
            self.roll(5).to_string()
        };
        let ty = self.pick(&TYPES[1..]);
        self.add(&new, ty, Kind::Word, false);
        self.loops += 1;
        let text = match form {
            0..=3 => {
                let step = self.pick(&["++", " += 2", "--"]);
                let (first, test) = if step == "--" {
                    (bound.as_str(), format!("{name} > 0"))
                } else {
                    ("0", format!("{name} < {bound}"))
                };
                let body = self.block(depth, Some(&new));
                format!("for ({ty} {name} = {first}; {test}; {name}{step}) {body}")
            }
            4 | 5 => {
                let body = self.block(depth, None);
                format!(
                    "{{\n{ty} {name} = {bound};\nwhile ({name} > 0) {{\n--{name};\n{body}}}\n}}\n"
                )
            }
            6 => {
                let test = self.word(1);
                let body = self.block(depth, None);
                format!(
                    "{{\n{ty} {name} = 0;\ndo {{\n++{name};\n{body}}} while ({name} < {bound} && {test});\n}}\n"
                )
            }
            _ => {
                let list = self.pick(&arrays);
                let (written, ty) = self.pick(&[(ty, ty), ("auto", list.ty)]);
                self.places[kept].ty = ty;
                let body = self.block(depth, Some(&new));
                format!("for ({written} {name} : {}) {body}", list.text)
            }
        };
        self.loops -= 1;
        self.places.truncate(kept);
        self.blocks.pop();
        text
    }

    fn statement(&mut self, depth: u64) -> String {
        match self.roll(if depth == 0 { 15 } else { 24 }) {
            0..=4 => self.assignment(),
            5 | 6 => self.local(),
            7 => self.array(),
            8 | 9 => self.alias(),
            10 => self.repoint(),
            11 => self.heap(),
            12 if self.loops > 0 => {
                let jump = self.pick(&["break", "continue"]);
                format!("if ({}) {jump};\n", self.word(1))
            }
            13 => format!("if ({}) return {};\n", self.word(1), self.word(1)),
            12 | 14 => ";\n".into(),
            15 | 16 => {
                let test = self.word(2);
                format!("if ({test}) {}", self.block(depth - 1, None))
            }
            17 => {
                let test = self.word(1);
                let [yes, no] = [(); 2].map(|_| self.block(depth - 1, None));
                format!("if ({test}) {yes}else {no}")
            }
            18..=22 => self.cycle(depth - 1),
            _ => self.block(depth - 1, None),
        }
    }

    /// The parameters are in the outermost block of the body.
    fn body(&mut self, depth: u64, count: u64, record: Option<&[Type]>) -> String {
        let mut text = String::new();
        if let Some(fields) = record
            && self.roll(2) == 0
        {
            text += &self.record(fields);
        }
        for _ in 0..count {
            text += &self.statement(depth);
        }
        format!("{{\n{text}return {};\n}}\n", self.word(2))
    }

    /// Words, and unless the function writes to its object also references.
    fn parameters(&mut self, record: Option<&[Type]>, words: bool) -> Vec<String> {
        self.blocks = vec![vec![]];
        let count = 1 + self.roll(4);
        let mut all = vec![];
        for _ in 0..count {
            let ty = self.pick(&TYPES);
            let new = self.declare();
            let name = &new.text;
            all.push(match (self.roll(if words { 5 } else { 9 }), record) {
                (5, _) => {
                    let count = 1 + self.roll(4);
                    self.add(&new, ty, Kind::Array(count), false);
                    format!("const {ty} (&{name})[{count}]")
                }
                (6, Some(fields)) => {
                    // Calls mention this name too, so no local may hide it.
                    let new = self.name(format!("r{}", new.id));
                    self.members(&new, fields, false);
                    let k = self.number;
                    self.calls.push((format!("{}.g{k}", new.text), 1));
                    let form = self.pick(&["R# ", "const R# &"]);
                    form.replace('#', &k.to_string()) + &new.text
                }
                (6..=8, _) => {
                    self.add(&new, ty, Kind::Word, false);
                    format!("const {ty} &{name}")
                }
                _ => {
                    self.add(&new, ty, Kind::Word, true);
                    format!("{ty} {name}")
                }
            });
        }
        all
    }

    fn fields(&mut self, fields: &[Type], writable: bool) {
        for (i, ty) in fields.iter().enumerate() {
            let new = self.name(format!("m{i}"));
            let form = self.pick(&["this->", ""]);
            self.add(&new, ty, Kind::Part, writable).text = format!("{form}m{i}");
        }
    }

    /// A named constant or an enumerator.
    fn constant(&mut self) -> String {
        let k = self.number;
        let ty = self.pick(&TYPES);
        let value = self.literal();
        let name = self.name(format!("C{k}"));
        let form = self.roll(4);
        let place = self.add(&name, ty, Kind::Part, false);
        match form {
            0 => format!("constexpr {ty} C{k} = static_cast<{ty}>({value});\n"),
            1 => format!("static const {ty} C{k} = static_cast<{ty}>({value});\n"),
            2 => format!("enum E{k} : unsigned char {{ B{k} = 200, C{k} }};\n"),
            _ => {
                place.text = format!("static_cast<int>(E{k}::C{k})");
                format!("enum class E{k} : unsigned short {{ B{k} = 7, C{k} }};\n")
            }
        }
    }

    /// Functions whose answer tells which overload or specialization a type
    /// selects. The overloads for promoted types make every call clear.
    fn choices(&mut self) -> String {
        let k = self.number;
        let mut text = String::new();
        for (i, ty) in TYPES.iter().enumerate() {
            if i >= 6 || self.roll(3) == 0 {
                let result = self.pick(&TYPES[6..]);
                let form = self.pick(&["#", "x ^ #", "x & #", "(x < 1) + #"]);
                let body = form.replace('#', &(10 + i).to_string());
                text += &format!("static {result} o{k}({ty} x) {{ return {body}; }}\n");
            }
        }
        self.calls.push((format!("o{k}"), 1));
        text += &format!("template<class T> struct V{k} {{ static constexpr int v = 1; }};\n");
        for (i, ty) in TYPES.iter().enumerate() {
            if self.roll(3) == 0 {
                text += &format!(
                    "template<> struct V{k}<{ty}> {{ static constexpr int v = {}; }};\n",
                    20 + i
                );
            }
        }
        // The header names are other types than their equally large relatives.
        let named = self.pick(&[
            "uint64_t",
            "int64_t",
            "size_t",
            "ptrdiff_t",
            "uint32_t",
            "int16_t",
            "uint8_t",
        ]);
        let form = match self.roll(8) {
            0 => "if constexpr (sizeof(T) == 8) return 1; else return 2;".to_string(),
            1 => "return x ^ sizeof(T);".into(),
            2..=4 => format!("return V{k}<T>::v;"),
            _ => format!("return o{k}(x) + V{k}<T>::v;"),
        };
        text += &format!("template<class T> static long t{k}(T x) {{ {form} }}\n");
        self.calls.push((format!("t{k}"), 1));
        let ty = self.pick(&TYPES);
        let callee = self.pick(&["o", "t"]);
        text += &format!(
            "static long w{k}({ty} x) {{ return {callee}{k}(static_cast<{named}>(x)); }}\n"
        );
        self.calls.push((format!("w{k}"), 1));
        text
    }

    /// Everything one function needs, and the function.
    fn function(&mut self) -> (String, String) {
        let k = self.number;
        let mut text = String::new();
        if self.roll(2) == 0 {
            text += &self.constant();
        }
        let shared = self.places.clone();
        if self.roll(2) == 0 {
            let [ty, wide] = [(); 2].map(|_| self.pick(&TYPES[1..]));
            let generic = self.roll(3) == 0;
            let params = self.parameters(None, !generic);
            let count = self.roll(3);
            let body = self.body(0, count, None);
            let header = format!("static {ty} h{k}({}) {body}", params.join(", "));
            let callee = if generic {
                // Give one of the types a name.
                text += "template<class T> ";
                text += &header.replacen(ty, "T", 1);
                format!("h{k}<{wide}>")
            } else {
                text += &header;
                format!("h{k}")
            };
            if !params.iter().any(|p| p.ends_with(']')) {
                self.calls.push((callee, params.len() as u64));
            }
        }
        if self.roll(2) == 0 {
            text += &self.choices();
        }
        let count = 1 + self.roll(3);
        let fields = (0..count).map(|_| self.pick(&TYPES)).collect::<Vec<_>>();
        let record = self.roll(2) == 0;
        let method = record && self.roll(2) == 0;
        let writes = method && self.roll(3) > 0;
        if record {
            text += &format!("struct R{k} {{\n");
            for (i, ty) in fields.iter().enumerate() {
                text += &format!("{ty} m{i};\n");
            }
            self.places = shared.clone();
            self.fields(&fields, false);
            self.blocks = vec![vec![]];
            let new = self.declare();
            let [ty, result] = [(); 2].map(|_| self.pick(&TYPES));
            self.add(&new, ty, Kind::Word, true);
            let body = self.body(0, 1, None);
            text += &format!("{result} g{k}({ty} {}) const {body}", new.text);
        }
        self.places = shared;
        if method {
            self.fields(&fields, writes);
            self.calls.push((format!("g{k}"), 1));
        } else if record {
            text += "};\n";
        }
        let known = (record && !method).then_some(&fields[..]);
        let params = self.parameters(known, writes).join(", ");
        let count = 1 + self.roll(5);
        let body = self.body(2, count, known);
        let suffix = if method && !writes { " const" } else { "" };
        let result = self.pick(&TYPES);
        text += &format!("{result} f{k}({params}){suffix} {body}");
        if method {
            text += "};\n";
            (format!("R{k}::f{k}"), text)
        } else {
            (format!("f{k}"), text)
        }
    }
}

/// The qualified name of a function, and its source with all it needs.
pub fn function(seed: u64, number: u64) -> (String, String) {
    let mut writer = Writer {
        state: (seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (number + 1) << 20,
        number,
        ..Default::default()
    };
    for _ in 0..8 {
        writer.roll(2);
    }
    writer.function()
}
