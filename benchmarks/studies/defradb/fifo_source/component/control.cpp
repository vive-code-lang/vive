#include <cstddef>
#include <cstdint>
#include <deque>

extern "C" void clone_doc(void *, const void *);
extern "C" void vive_rust_drop_doc(void *);
extern "C" std::uint64_t observe_doc(const void *, std::uint64_t);

namespace {
// Geometry comes from the same Doc and provider used by the Rust and Vive arms.
struct alignas(8) Doc {
    std::byte data[64];
    explicit Doc(const void *row) { clone_doc(data, row); }
    ~Doc() { vive_rust_drop_doc(data); }
    Doc(const Doc &) = delete;
    Doc &operator=(const Doc &) = delete;
};
static_assert(sizeof(Doc) == 64 && alignof(Doc) == 8);
}

extern "C" std::uint64_t cpp_window(const void *data, std::size_t n, std::size_t width) {
    std::deque<Doc> q;
    const auto *rows = static_cast<const std::byte *>(data);
    for (std::size_t i = 0; i < n; ++i) {
        q.emplace_back(rows + i * sizeof(Doc));
        if (q.size() > width) q.pop_front();
    }
    bool earlier = q.size() >= width;
    if (earlier) q.pop_front();
    std::uint64_t h = 7 + earlier;
    while (!q.empty()) {
        h = observe_doc(q.front().data, h);
        q.pop_front();
    }
    return h;
}
