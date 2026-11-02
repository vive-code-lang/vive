#include "valid_utf8.hpp"
#include <cstring>
#include <string>
#include <string_view>

using Word = std::uint64_t;
extern "C" bool text_meter(Word, Word);

static bool whitespace(UChar32 c, bool unicode) {
    if (!unicode) return c == ' ' || c == '\t' || c == '\n' || c == '\f' || c == '\r';
    return (c >= 9 && c <= 13) || c == 0x20 || c == 0x85 || c == 0xa0 || c == 0x1680 ||
           (c >= 0x2000 && c <= 0x200a) || c == 0x2028 || c == 0x2029 || c == 0x202f ||
           c == 0x205f || c == 0x3000;
}

// Advance across either separators or a word, from either end of the remaining view.
static std::size_t advance(std::string_view text, std::size_t pos, std::size_t limit,
                           bool back, bool spaces, bool unicode) {
    auto bytes = reinterpret_cast<const std::uint8_t *>(text.data());
    while (pos != limit) {
        auto next = pos;
        UChar32 c;
        if (!unicode) c = back ? bytes[--next] : bytes[next++];
        else if (back) U8_PREV_UNSAFE(bytes,next,c);
        else U8_NEXT_UNSAFE(bytes,next,c);
        if (whitespace(c,unicode) != spaces) break;
        pos = next;
    }
    return pos;
}

static Word visit(std::string_view text, Word op, std::uint8_t *dst) {
    Word score = 0, count = 0;
    auto emit = [&](std::string_view item) {
        Word size = item.size();
        score = score*257+size+1;
        if (dst) {
            for (unsigned j = 0; j < 8; ++j) *dst++ = size >> (8*j);
            std::memcpy(dst,item.data(),item.size()); dst += item.size();
        }
        ++count;
    };
    std::size_t lo = 0, hi = text.size();
    const bool unicode = op >= 9, lines = op >= 6 && op < 9;
    if ((op >= 3 && op < 6) || op >= 12) {
        Word method = op%3;
        if (method != 1) lo = advance(text,lo,hi,false,true,unicode);
        if (method != 0) hi = advance(text,hi,lo,true,true,unicode);
        emit(text.substr(lo,hi-lo));
        return score;
    }
    bool pending = !text.empty();
    if (lines && hi && text.back() == '\n') --hi;
    while (pending) {
        const bool back = op%3 == 1 || (op%3 == 2 && (count & 1));
        std::size_t first = lo, last = hi;
        if (lines) {
            auto remaining = text.substr(lo,hi-lo);
            auto nl = back ? remaining.rfind('\n') : remaining.find('\n');
            if (nl == remaining.npos) pending = false;
            else if (back) { first = lo+nl+1; hi = lo+nl; }
            else { last = lo+nl; lo = last+1; }
            if (last > first && last < text.size() && text[last] == '\n' && text[last-1] == '\r') --last;
        } else if (back) {
            hi = advance(text,hi,lo,true,true,unicode);
            if (hi == lo) break;
            last = hi; first = hi = advance(text,hi,lo,true,false,unicode);
        } else {
            lo = advance(text,lo,hi,false,true,unicode);
            if (hi == lo) break;
            first = lo; last = lo = advance(text,lo,hi,false,false,unicode);
        }
        emit(text.substr(first,last-first));
    }
    return score;
}

extern "C" bool cpp_words(const std::uint8_t *raw, std::size_t n, std::uint8_t *out, std::size_t,
                          Word lo, Word hi, Word op, Word *result) {
    if (!valid_utf8(raw,n) || lo > hi || hi > n) return false;
    std::string owner(reinterpret_cast<const char *>(raw),n);
    auto view = std::string_view(owner).substr(lo,hi-lo);
    text_meter(1,0); *result = visit(view,op,nullptr); text_meter(0,*result);
    return visit(view,op,out) == *result;
}
