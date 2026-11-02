#include "text_corpus.hpp"
#include <cstring>
using namespace primitive;

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Iterate = bool (*)(const Byte *, std::size_t, Byte *, std::size_t,
                             Word, Word, Word, Word, Word *);
    auto iterate = reinterpret_cast<Iterate>(symbol);
    auto text = text_corpus(settings.shape, settings.seed);
    auto has = [&](std::string_view key) { return settings.shape.find(key) != settings.shape.npos; };
    const Word style = has("alternating") ? 2 : has("reverse") ? 1 : 0;
    const Word family = has("indices") ? 0 : has("chars") ? 1 : 2;
    const std::size_t count = family == 2 ? text_size : text.scalars.size();
    std::vector<Byte> expected(count*16+1, 0xa5), output(expected.size(), 0xa5);
    std::size_t left = 0, right = count;
    for (std::size_t i = 0; i < count; ++i) {
        const auto at = (style == 1 || (style == 2 && i%2)) ? --right : left++;
        const Word index = family == 0 ? text.scalars[at].offset : UINT64_MAX;
        const Word value = family == 2 ? text.data()[at] : text.scalars[at].value;
        for (unsigned j = 0; j < 8; ++j) {
            expected[16*i+j] = index >> (8*j);
            expected[16*i+8+j] = value >> (8*j);
        }
    }
    Word result = 0;
    auto call = [&](std::size_t cap) {
        return iterate(text.data(), text_size, output.data(), cap, 0, text_size, style, family, &result);
    };
    require(call(count*16) && result == count && expected == output, "iterator records");
    require(!call(count*16-1), "iterator accepted a short output record");
    return measure(settings, [&](Word i) {
        call(count*16);
        return result + output[(i % count)*16+8];
    });
}
