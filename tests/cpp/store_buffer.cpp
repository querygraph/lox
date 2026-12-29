#include <atomic>
#include <thread>

std::atomic<unsigned> a{0u}, b{0u};

unsigned left() {
    a.store(1u);
    return b.load();
}

//@ concurrent left
//@ ensures saw_b || result != 0u
unsigned right() {
    b.store(1u);
    return a.load();
}

int main() {
    unsigned x = 0u;
    std::thread worker([&] { x = left(); });
    unsigned y = right();
    worker.join();
    return x == 0u && y == 0u;
}
