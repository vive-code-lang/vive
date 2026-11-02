#include "bench.hpp"
#include <array>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Read = bool (*)(const Byte *,std::size_t,Word,Word,Word,Word,Word *,Word *);
    auto read = reinterpret_cast<Read>(symbol);
    std::array<Byte,48> src{};
    for (unsigned i = 0; i < src.size(); ++i) src[i] = (i*37+settings.seed)^(i>>1);
    const auto shape = settings.shape;
    const Word mode = shape.starts_with("msb") ? 0 : shape.starts_with("signed") ? 1 : shape == "le-unary" ? 3 : 2;
    const Word width = shape.ends_with("64") ? 64 : mode == 0 ? 13 : mode == 1 ? 17 : mode == 2 ? 11 : 32;
    if (mode == 3) for (std::size_t i = 0; i < src.size(); ++i) src[i] = i%4 == 0 ? 0xff : 0x7b;
    auto position = [&](Word i) { return 8*(i%24)+1+(i%7); };
    Word value = 0, next = 0;
    auto call = [&](Word pos) { return read(src.data(),src.size(),pos,src.size()*8,width,mode,&value,&next); };
    for (Word i = 0; i < 48; ++i) {
        Word pos = position(i), expected = 0, consumed = width;
        if (mode == 3) {
            while ((src[(pos+expected)/8] >> ((pos+expected)%8)) & 1) ++expected;
            consumed = expected+1;
        } else {
            for (Word j = 0; j < width; ++j) {
                auto bit = (src[(pos+j)/8] >> (mode == 2 ? (pos+j)%8 : 7-(pos+j)%8)) & 1;
                if (mode == 2) expected |= Word(bit)<<j; else expected = expected*2+bit;
            }
            if (mode == 1 && width < 64 && (expected & (Word{1}<<(width-1)))) expected |= UINT64_MAX<<width;
        }
        require(call(pos) && value == expected && next == pos+consumed, "bit field value and committed cursor");
    }
    value = next = UINT64_MAX;
    require(!call(src.size()*8) && value == UINT64_MAX && next == UINT64_MAX, "short field changed outputs");
    return measure(settings,[&](Word i) { call(position(i)); return value+next; });
}
