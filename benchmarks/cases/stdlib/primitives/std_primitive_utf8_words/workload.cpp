#include "bench.hpp"
#include <string>
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Visit = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word, Word, Word, Word *);
    auto visit = reinterpret_cast<Visit>(symbol);
    auto shape = settings.shape;
    std::vector<std::string> items;
    std::string body;
    Word op = 0;
    auto add = [&](std::string item, std::string_view separator) {
        body += item; body += separator; items.push_back(std::move(item));
    };
    if (shape == "ascii-trim" || shape == "unicode-trim") {
        const bool unicode = shape == "unicode-trim";
        op = unicode ? 14 : 5;
        auto padding = unicode ? std::string("\u3000\t\u00a0") : std::string(" \r\f");
        body = padding+std::string(80,' '); add("é x",padding); body += std::string(90,' ');
    } else {
        for (unsigned i = 0; i < 24; ++i) {
            if (shape == "ascii-words-dense") { add("x"," "); add("yy","\t"); }
            else if (shape == "ascii-words-alternating") { op = 2; add("\vx\v","\t"); add("z","\n"); }
            else if (shape == "lines-crlf-reverse") { op = 7; add("x","\r\n"); add("abc","\r\n"); }
            else if (shape == "lines-blank-alternating") { op = 8; add("é","\n"); add("","\n"); add("ab","\r\n"); }
            else { op = 11; add("中","\u1680"); add("é","\u2003"); add("ß","\u2028"); add("🙂","\u3000"); }
        }
    }
    std::string raw = "abcde"+body+"xyz";
    std::vector<Byte> wanted;
    Word digest = 0;
    std::size_t lo = 0, hi = items.size();
    while (lo != hi) {
        Word ordinal = lo+items.size()-hi;
        const auto &item = items[(op == 7 || ((op == 2 || op == 8 || op == 11) && ordinal%2)) ? --hi : lo++];
        Word n = item.size(); digest = digest*257+n+1;
        for (unsigned b = 0; b < 8; ++b) wanted.push_back(n >> (8*b));
        wanted.insert(wanted.end(),item.begin(),item.end());
    }
    wanted.resize(wanted.size()+9,0xa5);
    std::vector<Byte> output(wanted.size(),0xa5);
    Word result = 0;
    auto call = [&] { return visit(reinterpret_cast<const Byte *>(raw.data()),raw.size(),output.data(),output.size(),
                                   5,5+body.size(),op,&result); };
    require(call() && result == digest && output == wanted, "borrowed word/line result records");
    return measure(settings, [&](Word) { call(); return result+output[0]; });
}
