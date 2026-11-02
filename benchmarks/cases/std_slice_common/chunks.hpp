// Reuse the same resident storage and lexicographic owner comparison as the iter control.
#define state_query directional_query
#include "historical.cpp"
#undef state_query

static Word read_chunk(Word h, std::span<const Item> part) {
    h = h*33 + part.size();
    return part.empty() ? h : h*33 + (compare(part.front(), part.back()) == 0);
}

extern "C" bool state_query(const Fixture *fixture, Word mode, Word *result) {
    const auto data = std::span<const Item>(fixture->data);
    Word h = 7;
    if (mode == 0) { *result = read_chunk(h, data); return true; }
    const std::size_t widths[] = {0,1,3,8,1,3,8,3,3,8,SIZE_MAX,SIZE_MAX};
    const std::size_t width = widths[mode], n = data.size();
    const bool windows = mode <= 3 || mode == 11;
    const bool exact = mode >= 8 && mode <= 10;
    const bool reverse = mode == 7 || mode == 9;
    const bool alternate = mode == 3 || mode == 6 || mode == 7 || mode == 9;
    std::size_t first = 0;
    std::size_t last = windows ? (width <= n ? n-width+1 : 0) : n/width + (!exact && n%width != 0);
    bool back = false;
    while (first < last) {
        const auto index = back ? --last : first++;
        std::span<const Item> part;
        if (windows) part = data.subspan(index, width);
        else if (reverse) {
            const auto stop = n-index*width, size = std::min(stop, width);
            part = data.subspan(stop-size, size);
        } else {
            const auto start = index*width;
            part = data.subspan(start, std::min(n-start, width));
        }
        h = read_chunk(h, part);
        back ^= alternate;
    }
    if (exact) h = read_chunk(h, reverse ? data.first(n%width) : data.last(n%width));
    *result = h;
    return true;
}
