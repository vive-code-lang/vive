// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <algorithm>
#include <array>
#include <string>
#include <string_view>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Entry = bool (*)(const Byte *,std::size_t,const Byte *,std::size_t,const Byte *,std::size_t,Word,
                       Byte *,std::size_t,Word *);
const Byte *bytes(std::string_view s) { return reinterpret_cast<const Byte *>(s.data()); }

const std::string_view version = "bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq";
struct Fixture { std::string_view field, scalar, wire; };
const Fixture fields[]{
    {"name", "\x64" "John",
     "\xa1\x65" "delta" "\xa1\x63" "lww" "\xa4\x64" "data" "\x45\x64" "John" "\x68" "priority"
     "\x01\x69" "fieldName" "\x64" "name" "\x73" "collectionVersionID" "\x78\x3b"
     "bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq"},
    {"age", "\x18\x1b",
     "\xa1\x65" "delta" "\xa1\x63" "lww" "\xa4\x64" "data" "\x42\x18\x1b" "\x68" "priority"
     "\x01\x69" "fieldName" "\x63" "age" "\x73" "collectionVersionID" "\x78\x3b"
     "bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq"},
};

bool write(Entry fn, const Fixture &item, std::string_view name, std::string_view id, Byte *out,
           std::size_t cap, Word &used) {
    return fn(bytes(name),name.size(),bytes(id),id.size(),bytes(item.scalar),item.scalar.size(),1,out,cap,&used);
}

void expected(Entry fn, const Fixture &item, std::string_view name, std::string_view id,
              std::size_t cap, bool ok, std::size_t prefix) {
    std::array<Byte,160> out, gold;
    out.fill(0xad); gold=out;
    std::copy_n(bytes(item.wire),prefix,gold.begin());
    Word used=UINT64_MAX;
    bench::require(write(fn,item,name,id,out.data(),cap,used) == ok && out == gold &&
                   used == (ok ? prefix : UINT64_MAX), "unexpected LWW wire bytes, refusal prefix or length");
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto fn = reinterpret_cast<Entry>(symbol);
    require(settings.shape == "users-genesis", "unknown LWW field fixture");
    for (const auto &item : fields) {
        expected(fn,item,item.field,version,item.wire.size(),true,item.wire.size());
        expected(fn,item,item.field,version,item.wire.size()-1,false,0);
        const auto field_start = item.wire.find("fieldName") + std::string_view("fieldName").size();
        const auto version_start = item.wire.find("collectionVersionID") + std::string_view("collectionVersionID").size();
        expected(fn,item,"\xc0\x80",version,160,false,field_start);
        expected(fn,item,item.field,"\xed\xa0\x80",160,false,version_start);
    }
    std::array<Byte,160> output{};
    Word used=7;
    require(!fn(output.data(),4,bytes(version),version.size(),bytes(fields[0].scalar),fields[0].scalar.size(),
                1,output.data(),output.size(),&used) && used == 7 && output == std::array<Byte,160>{},
            "accepted aliased LWW field/output");
    return measure(settings,[&](Word) {
        Word sum=0;
        for (const auto &item : fields) {
            const bool ok=write(fn,item,item.field,version,output.data(),output.size(),used);
            sum += used + output[0] + ok;
        }
        return sum;
    });
}
