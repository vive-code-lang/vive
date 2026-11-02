// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <vector>

namespace {
using Word = std::uint64_t;
using Byte = std::uint8_t;
using Write = bool (*)(Byte *, std::size_t, Word, Word, Word *);
struct Number { Word id; std::vector<Byte> wire; };
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    require(settings.shape == "short-id-widths", "unknown document index-key shape");
    const auto write = reinterpret_cast<Write>(symbol);
    const std::vector<Number> ids{{0,{}}, {1,{1}}, {239,{239}}, {240,{240,0}}, {2287,{247,255}},
            {2288,{249,8,240}}, {65536,{250,1,0,0}}, {UINT64_MAX,{255,255,255,255,255,255,255,255,255}}};
    std::array<Byte,17> output;
    for (const auto &number : ids) for (Word alias : {0,1}) {
        output.fill(0x9a);
        auto expected = output;
        const char *prefix = alias ? "/d/r" : "/d/s";
        std::copy_n(prefix,4,expected.begin()+1);
        std::size_t end = 5;
        if (number.id) {
            expected[end++] = '/';
            std::copy(number.wire.begin(),number.wire.end(),expected.begin()+end);
            end += number.wire.size();
        }
        if (alias) expected[end++] = '/';
        Word used = UINT64_MAX;
        require(write(output.data()+1,15,number.id,alias,&used) && used == end-1 && output == expected,
                "incorrect document-index bytes");
        output.fill(0x9a);
        const auto pristine = output;
        used = UINT64_MAX;
        require(!write(output.data()+1,end-2,number.id,alias,&used) && used == UINT64_MAX && output == pristine,
                "short document-index output changed");
    }
    Word used = 73;
    const auto pristine = output;
    require(!write(output.data(),output.size(),1,2,&used) && !write(nullptr,15,1,0,&used) &&
            !write(reinterpret_cast<Byte *>(&used),sizeof used,1,0,&used) && used == 73 && output == pristine,
            "invalid document-index write accepted");
    return measure(settings, [&](Word i) {
        const auto &number = ids[(i/2) % ids.size()];
        Word length = 0;
        const bool ok = write(output.data(),15,number.id,i%2,&length);
        return length + output[3] + ok;
    });
}
