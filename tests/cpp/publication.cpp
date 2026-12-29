#include <atomic>
#include <thread>

unsigned payload = 0u;
std::atomic<bool> ready{false};

void publish() {
    payload = 42u;
    ready.store(true, std::memory_order_release);
}

//@ concurrent publish
//@ returns saw_ready ? 42u : 0u
unsigned receive() {
    return ready.load(std::memory_order_acquire) ? payload : 0u;
}

int main() {
    if (receive() != 0u) return 1;
    std::thread writer(publish);
    unsigned answer = receive();
    writer.join();
    if (answer != 0u && answer != 42u) return 2;
    return receive() == 42u ? 0 : 3;
}
