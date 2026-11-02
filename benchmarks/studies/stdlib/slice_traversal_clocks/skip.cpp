// The historical C++20 program implements the first four iterator operations.
#define state_query original_order_query
#include "stock.cpp"
#undef state_query

extern "C" bool state_query(const Fixture *fixture, Word mode, Word *result) {
    if (mode <= 3) return original_order_query(fixture, mode, result);
    auto remaining = std::span<const Item>(fixture->data);
    Word hash = 7;
    if (remaining.empty()) { *result = hash; return true; }
    const auto &pivot = remaining[remaining.size() / 2];
    if (mode == 6) {
        const auto copy = remaining.subspan(remaining.size() / 4);
        hash = digest(hash, copy.front(), pivot) * 33 + remaining.size();
    } else if (mode == 7) {
        remaining = remaining.subspan(remaining.size());
        hash = hash * 33 + remaining.size();
    } else {
        const std::size_t skip = mode == 4 ? 3 : 31;
        while (remaining.size() > skip) {
            if (mode == 4) {
                hash = digest(hash, remaining[skip], pivot);
                remaining = remaining.subspan(skip + 1);
            } else {
                hash = digest(hash, remaining[remaining.size() - skip - 1], pivot);
                remaining = remaining.first(remaining.size() - skip - 1);
            }
        }
    }
    *result = hash;
    return true;
}
