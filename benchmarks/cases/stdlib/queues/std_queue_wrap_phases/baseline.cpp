#include "controls.cpp"

extern "C" bool wrap_words_mark(Word phase, Word boundary);

extern "C" bool run_wrap_words_phase(Word n, Word mode, Word phase, Word *out) {
    return wrap_words(n, mode, out, [phase](Word boundary) { wrap_words_mark(phase, boundary); });
}
