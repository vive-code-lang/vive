#include "mutation.hpp"

static void flip(std::span<Word> view) { std::reverse(view.begin(), view.end()); }

static Word walk(std::span<Word> data, Word width, Word kind, bool alternate) {
    const bool reverse = kind & 1, exact = kind >= 2;
    auto remainder = data.size()%width;
    Word first = 0, last = data.size()/width + (!exact && remainder != 0), visits = 0;
    bool back = false;
    while (first < last) {
        auto index = back ? --last : first++;
        if (reverse) {
            auto stop = data.size()-index*width;
            auto size = std::min<Word>(width, stop);
            flip(data.subspan(stop-size, size));
        } else {
            auto start = index*width;
            flip(data.subspan(start, std::min<Word>(width, data.size()-start)));
        }
        ++visits;
        back ^= alternate;
    }
    if (exact) { flip(reverse ? data.first(remainder) : data.last(remainder)); ++visits; }
    return visits;
}

static Word edge(std::span<Word> data, Word width, Word kind) {
    auto part = kind & 1 ? data.last(width) : data.first(width);
    flip(part);
    if (kind < 6) return 1;
    flip(kind & 1 ? data.first(data.size()-width) : data.subspan(width));
    return 2;
}

static Word middle(std::span<Word> data, Word width, Word kind) {
    bool reverse = kind & 1;
    auto rem = data.size()%width, count = data.size()/width;
    auto rest = reverse ? data.first(rem) : data.last(rem);
    auto row = count ? data.subspan((reverse ? rem : 0) + count/2*width, width) : data.first(0);
    if (kind < 10) {
        Word h = 0;
        for (Word x : row) h = h*33+x;
        for (Word x : rest) h = h*33+x;
        return h;
    }
    flip(row);
    flip(rest);
    return 1 + (count != 0);
}

extern "C" bool vive_mutation(Word n, Word width, Word kind, Word alternate, Word *out) {
    if (n == UINT64_MAX) return slice_clock_elapsed(width, out);
    auto words = make_words(n,5,11);
    rotation_meter(1);
    Word visits = kind < 4 ? walk(words,width,kind,alternate) :
                  kind < 8 ? edge(words,width,kind) : middle(words,width,kind);
    rotation_meter(0);
    *out = drain(words,visits);
    return true;
}
