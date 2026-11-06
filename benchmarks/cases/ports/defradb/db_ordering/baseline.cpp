// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstdint>
#include <cstdlib>
#include <memory>

using Word = std::uint64_t;
extern "C" Word *db_ordering_copy(const Word *, std::size_t);

static bool ordering(const Word *words, std::size_t count, Word *out) {
    const Word fields = words[0];
    Word decision = 0;
    if (fields != 0 && fields <= words[1]) {
        Word mismatches = 0, order = 2, index = 2 + 3 * fields;
        for (Word i = 0; i < fields; ++i, order += 3, index += 2) {
            if (order >= count) return false;
            if (words[order] != 1) break;
            if (order + 1 >= count || index >= count) return false;
            if (words[order + 1] != words[index]) break;
            if (order + 2 >= count || index + 1 >= count) return false;
            mismatches += words[order + 2] != words[index + 1];
            if (i + 1 == fields) decision = mismatches == 0 ? 1 : mismatches == fields ? 2 : 0;
        }
    }
    *out = decision;
    return true;
}

extern "C" bool cpp_db_ordering(const Word *data, std::size_t count, Word *out) {
    if (!out) return false;
    std::unique_ptr<Word, decltype(&std::free)> owned(db_ordering_copy(data, count), std::free);
    if (!owned) return false;
    return ordering(owned.get(), count, out);
}

#ifdef VIVE_BENCH_WORKSPACE
extern "C" bool cpp_ordering_words(const Word *words, std::size_t count, Word *out) {
    return ordering(words, count, out);
}
#endif
