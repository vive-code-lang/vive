#include "packed_corpus.hpp"
#include <array>
using namespace packed;

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Pair = bool (*)(const std::uint8_t *, std::size_t, Word, Word, Word, Word, Word *);
    auto pair = reinterpret_cast<Pair>(symbol);
    constexpr unsigned count = 64;
    std::array<Key, count> keys;
    std::array<std::size_t, count> starts;
    Key wire;
    for (unsigned i = 0; i < count; ++i) {
        keys[i] = index_key(permutation(i, count, settings.seed), settings.shape == "packed-pair-shared-prefix");
        starts[i] = wire.size()+1;
        append_key(wire, keys[i]);
    }
    Word answer = 0;
    auto call = [&](unsigned i, unsigned j) {
        return pair(wire.data(), wire.size(), starts[i], keys[i].size(), starts[j], keys[j].size(), &answer);
    };
    for (unsigned i = 0; i < count; ++i) {
        for (unsigned j : {i, (i+1)%count}) {
            const Word order = (keys[i] >= keys[j]) + (keys[i] > keys[j]);
            const Word equal = i == j;
            Word expected = fold_key(fold_key(fold(fold(order, equal), equal), keys[i]), keys[j]);
            require(call(i, j) && answer == expected, "packed pair comparison/prefix digest");
        }
    }
    return measure(settings, [&](Word i) {
        call(i%count, (i+1)%count);
        return answer;
    });
}
