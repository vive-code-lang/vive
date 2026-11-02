#include "boxed.hpp"
extern "C" bool cpp_boxed(Word n, Word spare, Word base, Word, Word *out) {
    return boxed_work<Pair>(n, spare, base, out,
        [](Word x) { return std::make_unique<std::array<Word, 2>>(std::array<Word, 2>{x, x ^ 90}); },
        [](const Pair &item) { return (*item)[0]; });
}
