// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstdint>
#include <cstdlib>
#include <dlfcn.h>
#include <iostream>
#include <string>
#include <vector>

using Byte = std::uint8_t;
using Word = std::uint64_t;
using Worker = bool (*)(Byte *, std::size_t, Word, Word, Word *);
struct Variant { std::string arm; unsigned offset; Worker worker; };

int main(int argc, char **argv) {
    if (argc < 2 || argc > 3) return 1;
    const bool smoke = argc == 3;
    std::vector<Variant> variants;
    for (unsigned offset : {0, 16, 32, 48}) {
        for (const char *arm : {"before", "after", "repair"}) {
            std::string path = std::string(argv[1]) + "/" + arm + "-" + std::to_string(offset) + ".so";
            auto library = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
            if (!library) throw std::runtime_error(dlerror());
            auto worker = reinterpret_cast<Worker>(dlsym(library, "vive_bench_video_backptr"));
            bench::require(worker && reinterpret_cast<std::uintptr_t>(worker) % 64 == offset, "entry placement");
            variants.push_back({arm, offset, worker});
        }
    }
    const std::array<std::array<Word, 2>, 7> shapes{{{1,128},{2,128},{3,128},{4,128},
                                                     {17,128},{17,4096},{64,4096}}};
    for (const auto &shape : shapes) {
        const Word back = shape[0], count = shape[1];
        std::array<std::vector<Byte>, 8> rows;
        for (std::size_t k = 0; k < rows.size(); ++k) {
            auto &row = rows[k];
            row.assign(back + count + 2, 0xa5);
            for (Word i = 0; i < back; ++i) row[1 + i] = Byte(i * 37 + k * 13 + 19);
            auto expected = row;
            for (Word i = 0; i < count; ++i) expected[1 + back + i] = row[1 + i % back];
            for (const auto &v : variants) {
                std::fill(row.begin() + 1 + back, row.end(), 0xa5);
                Word out = 123;
                bench::require(!v.worker(row.data() + 1, back + count - 1, back, count, &out) && out == 123,
                               "short window");
                bench::require(v.worker(row.data() + 1, back + count, back, count, &out) && out == count &&
                               row == expected, "copied bytes");
            }
        }
        const Word calls = smoke ? 32 : (count == 128 ? 262144 : 65536);
        for (unsigned block = 0; block < (smoke ? 1u : 24u); ++block) {
            Word seed = block < 12 ? 20261102 : 7112026;
            for (unsigned position = 0; position < variants.size(); ++position) {
                unsigned order = block < 12 ? position : unsigned(variants.size() - 1 - position);
                const auto &v = variants[(block + order) % variants.size()];
                auto sample = bench::measure(bench::Settings{"backptr", calls, seed}, [&](Word i) {
                    auto &row = rows[(seed + i) % rows.size()];
                    Word out;
                    bench::require(v.worker(row.data() + 1, back + count, back, count, &out), "packet refused");
                    return out + row[1 + back + i % count];
                });
                std::cout << back << '\t' << count << '\t' << v.offset << '\t' << block << '\t'
                          << v.arm << '\t' << sample.nanoseconds << '\t' << calls << '\t' << sample.checksum << '\n';
            }
        }
    }
}
