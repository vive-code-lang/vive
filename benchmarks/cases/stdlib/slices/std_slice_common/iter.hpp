// Extend the historical forward/backward Clang control with nth, nth_back and clone.
#define state_query directional_query
#include "historical.cpp"
#undef state_query

extern "C" bool state_query(const Fixture *fixture, Word mode, Word *result) {
    if (mode <= 3) return directional_query(fixture, mode, result);
    auto data = std::span<const Item>(fixture->data);
    Word h = 7;
    if (data.empty()) { *result = h; return true; }
    const auto& pivot = data[data.size()/2];
    if (mode == 6) {
        auto copy = data;
        h = digest(h, copy[copy.size()/4], pivot);
        *result = h * 33 + data.size();
        return true;
    }
    if (mode == 7) { *result = h * 33; return true; }
    std::size_t skip = mode == 4 ? 3 : 31;
    while (data.size() > skip) {
        const auto& value = mode == 4 ? data[skip] : data[data.size()-skip-1];
        h = digest(h, value, pivot);
        data = mode == 4 ? data.subspan(skip+1) : data.first(data.size()-skip-1);
    }
    *result = h;
    return true;
}
