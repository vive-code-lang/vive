#include "bench.hpp"

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Prefix = bool (*)(const Byte *,std::size_t,Word,const Byte *,std::size_t,Word,Word *);
    auto prefix = reinterpret_cast<Prefix>(symbol);
    auto shape = settings.shape;
    std::string pattern = shape == "exact" ? "[COLF]" : shape == "shifted-long" ? "<window align=middle" : "<window";
    std::string text = pattern;
    Word fold = shape != "exact";
    if (fold && shape != "shifted-long") text[1] = 'W';
    if (shape == "punctuation") text[0] = static_cast<char>(pattern[0]^32);
    const std::size_t at = 1+(settings.seed&7);
    text = std::string(at,'_')+text+">";
    Word value = 0;
    auto call = [&](Word offset) { return prefix(reinterpret_cast<const Byte *>(text.data()),text.size(),offset,
        reinterpret_cast<const Byte *>(pattern.data()),pattern.size(),fold,&value); };
    require(call(at) && value == (shape != "punctuation"), "ASCII prefix result");
    require(call(text.size()) && value == 0, "short ASCII prefix result");
    return measure(settings,[&](Word) { call(at); return value; });
}
