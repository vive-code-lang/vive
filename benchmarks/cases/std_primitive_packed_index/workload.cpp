#include "packed_corpus.hpp"
#include <array>
using namespace packed;

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Index = bool (*)(const std::uint8_t *, std::size_t, const std::uint8_t *,
                           std::size_t, Word, Word *);
    auto index = reinterpret_cast<Index>(symbol);
    constexpr unsigned count = 512;
    bool shuffled = settings.shape == "packed-index-shuffled-shared-all";
    std::array<unsigned, count> ids;
    Key wire;
    for (unsigned i = 0; i < count; ++i) {
        const unsigned rank = shuffled ? permutation(i, count, settings.seed) : i;
        ids[rank] = i;
        append_key(wire, index_key(rank, shuffled));
    }
    Key prefix = shuffled ? Key{'t'} : Key{'t', 0};
    unsigned limit = shuffled ? count : 64;
    Word expected = 1;
    for (unsigned rank = 0; rank < limit; ++rank)
        expected = fold(fold_key(expected, index_key(rank, shuffled)), ids[rank]);
    expected = fold(expected, limit);
    Word answer = 0;
    auto call = [&] { return index(wire.data(), wire.size(), prefix.data(), prefix.size(), limit, &answer); };
    require(call() && expected == answer, "ordered packed prefix index digest");
    return measure(settings, [&](Word) { call(); return answer; });
}
