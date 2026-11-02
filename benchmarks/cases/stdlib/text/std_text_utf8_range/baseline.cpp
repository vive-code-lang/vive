#include "text.hpp"
extern "C" bool vive_text_utf8_range(const Byte *raw, std::size_t n, const Byte *donor, std::size_t m,
                                     Byte *out, std::size_t, Word spare, Word lo, Word hi,
                                     Word from, Word limit, Word insert, Word *tag) {
    if (insert >= UINT64_MAX - 1) return vive_text_elapsed(insert, tag);
    std::string dest(reinterpret_cast<const char *>(raw), n), source(reinterpret_cast<const char *>(donor), m);
    if (spare) dest.reserve(n + spare);
    if (from > limit || !text_boundary(source, from) || !text_boundary(source, limit)) return false;
    std::string_view part = std::string_view(source).substr(from, limit-from);
    text_mark(1);
    if (!text_boundary(dest, lo) || (!insert && (lo > hi || !text_boundary(dest, hi)))) return false;
    if (insert) dest.insert(lo, part);
    else dest.replace(lo, hi-lo, part);
    text_mark(2);
    const Word fields[]{0, dest.size(), dest.capacity(), source.size(), part.size()};
    for (unsigned i = 0; i < 5; ++i) frame_word(out, i, fields[i]);
    out += 40;
    for (std::string_view data : {std::string_view(dest), std::string_view(source), part}) {
        std::memcpy(out, data.data(), data.size());
        out += data.size();
    }
    *tag = 0;
    return true;
}
