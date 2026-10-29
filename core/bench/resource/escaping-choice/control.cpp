#include <cstdint>
#include <cstdlib>
#include <new>
#include <utility>
#include <variant>
#include <unistd.h>

extern "C" {
void ec_require(bool);
bool ec_open_file(uint64_t, uint64_t *);
bool ec_open_pair(uint64_t, uint64_t *, uint64_t *);
bool ec_take_file(uint64_t, uint64_t *);
bool ec_take_pair(uint64_t, uint64_t, uint64_t *);
}

static size_t allocations;
void *operator new(size_t bytes) {
    ++allocations;
    if (void *p = std::malloc(bytes)) return p;
    throw std::bad_alloc();
}
void operator delete(void *p) noexcept { std::free(p); }
void operator delete(void *p, size_t) noexcept { std::free(p); }

class Fd {
    int value;
public:
    explicit Fd(uint64_t fd) : value(static_cast<int>(fd)) {}
    Fd(Fd &&other) noexcept : value(other.release()) {}
    ~Fd() { if (value >= 0) close(value); }
    int release() { return std::exchange(value, -1); }
};

template<class T> using Choice = std::variant<T, std::pair<T,T>>;

[[gnu::noinline]] static Choice<Fd> produce(uint64_t arm, uint64_t tag) {
    uint64_t a, b;
    if (!arm) {
        ec_require(ec_open_file(tag, &a));
        return Fd(a);
    }
    ec_require(ec_open_pair(tag, &a, &b));
    return std::pair(Fd(a), Fd(b));
}

[[gnu::noinline]] static uint64_t consume(Choice<Fd> ch) {
    uint64_t word;
    if (auto *file = std::get_if<Fd>(&ch)) {
        ec_require(ec_take_file(file->release(), &word));
    } else {
        auto &pair = std::get<std::pair<Fd,Fd>>(ch);
        ec_require(ec_take_pair(pair.first.release(), pair.second.release(), &word));
    }
    return word;
}

extern "C" bool vive_escape_two(uint64_t a, uint64_t b, uint64_t x, uint64_t y, uint64_t *out) {
    allocations = 0;
    auto left = produce(a, x);
    auto right = produce(b, y);
    auto tail = consume(std::move(right));
    *out = consume(std::move(left)) * 257 + tail;
    return true;
}
extern "C" size_t ec_control_aux() { return allocations; }
extern "C" size_t ec_control_layout(unsigned field) {
    if (field == 0) return sizeof(Choice<Fd>);
    if (field == 1) return alignof(Choice<Fd>);
    return sizeof(Choice<uint64_t>);
}
