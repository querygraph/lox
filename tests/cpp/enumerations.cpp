enum class Color : unsigned char { red, green, blue = 9 };
enum Shade : short { dark = -3, grey, light = 255 };
enum class Level { low = -1, high = 7 };

// A contract sees the number behind an enumerator.
//@ requires c <= 1 || c == 9
//@ returns c == 0 ? 1u : c == 1 ? 2u : 3u
unsigned rank(Color c) {
    switch (c) {
    case Color::red: return 1;
    case Color::green: return 2;
    case Color::blue: return 3;
    }
}

//@ returns x < 0 ? 254 : x == 0 ? 0 : 9
Color sign(int x) {
    Color c = x == 0 ? Color::red : Color::blue;
    if (x < 0) c = static_cast<Color>(-2);
    return c;
}

// Comparisons use the sign of the underlying type.
//@ returns s < 0 ? 1 : 0
int below_zero(Shade s) { return s < grey || s == grey || s == -1; }
//@ returns s
int promoted(Shade s) { return s; }
//@ returns x == -1 ? 1 : 0
int lowest(int x) { return static_cast<Level>(x) == Level::low; }
//@ returns a < b ? 1u : 0u
unsigned ordered(Level a, Level b) { return a < b; }

struct Lamp {
    Color color;
    Shade shade;
    //@ ensures this->color == (on ? 9 : 0)
    void set(bool on) { this->color = on ? Color::blue : Color::red; }
    //@ returns color == 9 && shade == 255
    bool bright() const { return color == Color::blue && shade == light; }
};

//@ returns i == 0u ? -3 : i == 1u ? 255 : 7
int listed(unsigned i) {
    Shade all[] = {dark, light};
    return i < 2 ? static_cast<int>(all[i]) : static_cast<int>(Level::high);
}

int main() {
    if (rank(Color::blue) != 3 || sign(-5) != static_cast<Color>(254)) return 1;
    if (!below_zero(dark) || below_zero(light) || promoted(grey) != -2) return 2;
    if (!lowest(-1) || lowest(1) || !ordered(Level::low, Level::high)) return 3;
    Lamp lamp{Color::red, light};
    lamp.set(true);
    return lamp.bright() && listed(0) == -3 && listed(5) == 7 ? 0 : 4;
}
