#include "historical.cpp"
extern "C" bool slice_clock_elapsed(Word, Word *);
extern "C" bool vive_reverse_region(Word n, Word cut, Word both, Word *out) {
    if (n == UINT64_MAX) return slice_clock_elapsed(cut,out);
#ifdef MATCHED_OWNER
    return vive_reverse_boxes(n,cut,both,out);
#else
    return vive_reverse_words(n,cut,both,out);
#endif
}
