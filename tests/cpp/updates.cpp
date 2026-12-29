#include <array>
#include <vector>

struct Pair {
    unsigned first, second;
    unsigned combine() const { return first ^ second; }
};

//@ returns y ^ (x + y + 1u)
unsigned change(unsigned x, unsigned y) {
    Pair p{x, y};
    p.second += p.first;
    p.first = y;
    ++p.second;
    return p.combine();
}

//@ requires i < 2u
//@ returns i == 0u ? (x + 2u) ^ 3u : 2u ^ (x + 3u)
unsigned add_at(unsigned x, unsigned i) {
    std::array<unsigned, 2> data{1u, 3u};
    data.at(i) += x;
    ++data.front();
    return data[0] ^ data.back();
}

//@ returns (x + y + 1u) ^ (x + 2u)
unsigned append(unsigned x, unsigned y) {
    std::vector<unsigned> data;
    data.push_back(x);
    data.push_back(y);
    data.front() += 2u;
    data.back() = data.at(0u) + y;
    --data[1];
    unsigned z = data.back();
    data.pop_back();
    return z ^ data.front();
}

int main() {
    for (unsigned x = 0; x < 256; ++x) {
        auto v = x - 3u;
        if (add_at(v, 0u) != ((v+2u) ^ 3u)) return 1;
        if (add_at(v, 1u) != (2u ^ (v+3u))) return 2;
        for (unsigned y = 0; y < 256; ++y) {
            if (change(v,y) != (y ^ (v+y+1u))) return 3;
            if (append(v,y) != ((v+y+1u) ^ (v+2u))) return 4;
        }
    }
    return 0;
}
