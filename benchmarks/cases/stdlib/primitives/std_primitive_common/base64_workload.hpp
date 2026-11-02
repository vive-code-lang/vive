#pragma once
#include "bench.hpp"
#include <array>
#include <vector>
namespace b64 {
using Byte = std::uint8_t; using Word = std::uint64_t;
inline bench::Sample exercise(void *symbol, const bench::Settings &settings, bool encode) {
    using Encode = bool (*)(const Byte *,std::size_t,Byte *,std::size_t,const Byte *,std::size_t,Word *);
    using Decode = bool (*)(const Byte *,std::size_t,Byte *,std::size_t,const Byte *,std::size_t,Word *,Word *);
    constexpr std::string_view alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    struct Quantum { std::array<Byte,3> raw; std::string_view text; };
    constexpr Quantum corpus[] = {{{0,0,0},"AAAA"},{{255,255,255},"////"},{{97,98,99},"YWJj"},
                                  {{102,111,111},"Zm9v"},{{127,0,128},"fwCA"},{{16,32,48},"ECAw"}};
    std::array<Byte,256> table; table.fill(255);
    for (unsigned i = 0; i < 64; ++i) table[alphabet[i]] = i;
    std::vector<Byte> raw, text;
    for (unsigned i = 0; i < 64; ++i) {
        const auto &q = corpus[(i+settings.seed)%6];
        raw.insert(raw.end(),q.raw.begin(),q.raw.end()); text.insert(text.end(),q.text.begin(),q.text.end());
    }
    if (settings.shape == "padded") { raw.push_back('f'); text.insert(text.end(),{'Z','g','=','='}); }
    Word expected_consumed = settings.shape == "padded" ? text.size()-2 : text.size();
    std::size_t cap = encode ? text.size() : raw.size();
    if (settings.shape == "limited") cap = 41;
    if (settings.shape == "invalid-middle") { text[96] = '?'; expected_consumed = 96; }
    std::size_t expected_size = encode ? text.size() : std::min<Word>(cap,expected_consumed*6/8);
    std::vector<Byte> output(cap+2,0xa5), expected = output;
    const auto &content = encode ? text : raw;
    std::copy_n(content.begin(),expected_size,expected.begin()+1);
    Word used = 0, consumed = 0;
    auto call = [&](std::size_t room) {
        if (encode) return reinterpret_cast<Encode>(symbol)(raw.data(),raw.size(),output.data()+1,room,
            reinterpret_cast<const Byte *>(alphabet.data()),alphabet.size(),&used);
        return reinterpret_cast<Decode>(symbol)(text.data(),text.size(),output.data()+1,room,
                                                table.data(),table.size(),&consumed,&used);
    };
    bench::require(call(cap) && used == expected_size && expected == output &&
                   (encode || consumed == expected_consumed), "Base64 frame, consumed and written counts");
    if (encode) bench::require(!call(cap-1) && expected == output, "short Base64 encode changed bytes");
    return bench::measure(settings,[&](Word i) { call(cap); return used+consumed+output[1+i%expected_size]; });
}
}
