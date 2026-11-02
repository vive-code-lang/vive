#include "bench.hpp"
#include <cstring>
#include <fstream>
#include <iterator>
#include <vector>

namespace {
using Word = std::uint64_t;
using Bytes = std::vector<std::uint8_t>;
using Rank = bool (*)(const std::uint8_t *, std::size_t, std::uint8_t *, std::size_t, Word, Word, Word *);
struct Row { Word id, bits; };
struct Shape { const char *name; unsigned dimensions; Word limit, composed; };
constexpr Shape shapes[] = {
    {"8d-k8-fused",8,8,0}, {"8d-k64-fused",8,64,0}, {"128d-k8-fused",128,8,0}, {"128d-k64-fused",128,64,0},
    {"8d-k8-composed",8,8,1}, {"8d-k64-composed",8,64,1}, {"128d-k8-composed",128,8,1}, {"128d-k64-composed",128,64,1},
};
Word load(const std::uint8_t *at) {
    Word value = 0;
    for (unsigned i = 0; i < 8; ++i) value |= Word(at[i]) << (i * 8);
    return value;
}
Word total_key(Word bits) {
    const Word sign = Word(1) << 63;
    return bits & sign ? ~bits : bits ^ sign;
}
void check(Rank rank, const Bytes &input, Word limit, Word composed) {
    std::vector<Row> oracle;
    for (std::size_t at = 0; at < input.size(); at += 16) oracle.push_back({load(input.data() + at), load(input.data() + at + 8)});
    std::sort(oracle.begin(), oracle.end(), [](Row a, Row b) {
        const auto x = total_key(a.bits), y = total_key(b.bits);
        return x < y || (x == y && a.id < b.id);
    });
    Bytes output(std::max<Word>(1, 16 * limit));
    Word retained = 0;
    bench::require(rank(input.data(), input.size(), output.data(), output.size(), limit, composed, &retained), "valid Flat ranking refused");
    bench::require(retained == std::min<Word>(limit, oracle.size()), "wrong Flat result length");
    for (Word i = 0; i < retained; ++i) {
        bench::require(load(output.data() + 16 * i) == oracle[i].id && load(output.data() + 16 * i + 8) == oracle[i].bits,
                       "wrong Flat neighbor or distance bits");
    }
}
Bytes edge_stream() {
    Bytes data;
    for (Word sign : {Word(0), Word(1) << 63}) {
        for (Word bits : {UINT64_C(0), UINT64_C(1), UINT64_C(0x3ff0000000000000), UINT64_C(0x7ff0000000000000),
                          UINT64_C(0x7ff0000000000001), UINT64_C(0x7ff8000000000000), UINT64_C(0x7fffffffffffffff)}) {
            for (Word id : {7, 2, 7}) {
                for (Word value : {id, bits | sign}) {
                    for (unsigned byte = 0; byte < 8; ++byte) data.push_back(value >> (8 * byte));
                }
            }
        }
    }
    return data;
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto *shape = std::find_if(std::begin(shapes), std::end(shapes), [&](const Shape &s) { return s.name == settings.shape; });
    require(shape != std::end(shapes), "unknown Flat score stream");
    std::ifstream file("scores-" + std::to_string(shape->dimensions) + ".bin", std::ios::binary);
    Bytes input{std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
    require(input.size() == 3084 * 16, "incomplete archived Flat score stream");
    const auto rank = reinterpret_cast<Rank>(symbol);
    const auto edges = edge_stream();
    check(rank, edges, 0, shape->composed);
    check(rank, edges, edges.size() / 16, shape->composed);
    check(rank, input, shape->limit, shape->composed);
    Bytes output(16 * shape->limit);
    Word retained;
    auto run = [&]() {
        require(rank(input.data(), input.size(), output.data(), output.size(),
                     shape->limit, shape->composed, &retained), "valid Flat ranking refused");
        return retained;
    };
    return bench::measure(settings, [&](Word) { run(); return load(output.data()) + load(output.data() + 8); });
}
