#include "boxed.hpp"
extern "C" bool cpp_boxed(Word n, Word spare, Word base, Word, Word *out) {
    return boxed_work<Word>(n, spare, base, out, [](Word x) { return x; }, [](Word x) { return x; });
}
