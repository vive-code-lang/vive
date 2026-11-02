#include "word-control.cpp"
extern "C" bool vive_text_elapsed(Word,Word *);

extern "C" bool vive_text_utf8_whitespace(const std::uint8_t *raw, std::size_t n,
    std::uint8_t *out, std::size_t cap, Word lo, Word hi, Word op, Word *score) {
    if (op >= UINT64_MAX-1) return vive_text_elapsed(op,score);
    return cpp_words(raw,n,out,cap,lo,hi,op,score);
}
