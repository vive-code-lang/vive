#include "clone-source.cpp"

template<class T, class Tag>
static void clone_frame(uint64_t *frame, uint64_t n, uint64_t m, uint64_t first, uint64_t end, uint64_t halt, Tag tag) {
    std::vector<T> dest, source;
    dest.reserve(n);
    source.reserve(m);
    for (uint64_t i = 0; i < n; ++i) dest.emplace_back(2000 + i);
    for (uint64_t i = 0; i < m; ++i) source.emplace_back(1000 + i);
    const bool matches = first <= end && end <= n && end - first == m;
    const uint64_t visits = matches ? std::min(m, halt) : 0;
    if (visits) std::copy_n(source.begin(), visits, dest.begin() + first);
    *frame++ = !matches ? 13 : (visits < m ? 17 : 11);
    *frame++ = visits;
    for (const auto &item : dest) *frame++ = tag(item);
    for (const auto &item : source) *frame++ = tag(item);
}

extern "C" bool bench_clone_frame(uint8_t *bytes, size_t, uint64_t n, uint64_t m, uint64_t first,
                                  uint64_t end, uint64_t halt, uint64_t mode, uint64_t *result) {
    auto *frame = reinterpret_cast<uint64_t *>(bytes);
    auto payload = [](const auto &item) { return (*item.data)[0]; };
    if (mode == 0) clone_frame<uint64_t>(frame, n, m, first, end, halt, [](uint64_t x) { return x; });
    else if (mode == 1) clone_frame<Item<true>>(frame, n, m, first, end, halt, payload);
    else clone_frame<Item<false>>(frame, n, m, first, end, halt, payload);
    *result = frame[0];
    return true;
}
