// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Link with the selected case's original workload.cpp to recover its checked corpus.
#include "bench.hpp"
#include <array>
#include <cstring>
#include <dlfcn.h>
#include <iostream>
#include <memory>
#include <string>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Kernel = bool (*)(const Byte *, size_t, Byte *, size_t, Word, Word *);
using Library = std::unique_ptr<void, decltype(&dlclose)>;
struct Arm { std::string label; Library library; Kernel call; };
struct Packet { std::vector<Byte> input, output; Word parameter; };
struct alignas(64) Plane { std::array<Byte, 32768 + 128> bytes; };
std::vector<Packet> packets;
Kernel original;

bool capture(const Byte *src, size_t size, Byte *dst, size_t capacity, Word parameter, Word *written) {
    if (!original(src, size, dst, capacity, parameter, written)) return false;
    packets.push_back({{src, src + size}, {dst, dst + *written}, parameter});
    return true;
}

Arm load(const char *label, const char *path, const char *symbol) {
    Library lib(dlopen(path, RTLD_NOW | RTLD_LOCAL), dlclose);
    if (!lib) throw std::runtime_error(dlerror());
    auto call = reinterpret_cast<Kernel>(dlsym(lib.get(), symbol));
    if (!call) throw std::runtime_error(dlerror());
    return {label, std::move(lib), call};
}

void run(const std::string &shape, Word calls, Word blocks, const std::vector<Arm> &arms) {
    const bench::Settings check{shape, 0, 718901};
    for (const auto &arm : arms) bench::exercise(reinterpret_cast<void *>(arm.call), check);
    original = arms.front().call;
    bench::exercise(reinterpret_cast<void *>(&capture), check);
    bench::require(packets.size() == 1 || packets.size() == 4, "unexpected registered packet count");
    const auto size = packets.front().input.size(), capacity = packets.front().output.size();
    const Word parameter = packets.front().parameter;
    std::vector<Plane> inputs(packets.size());
    Plane output{};
    for (size_t src_offset : {0, 1, 7, 16, 31, 63}) {
        for (size_t j = 0; j < packets.size(); ++j) {
            const auto &packet = packets[j];
            bench::require(packet.input.size() == size && packet.output.size() == capacity &&
                           packet.parameter == parameter && size + 128 <= inputs[j].bytes.size(),
                           "registered packet geometry differs");
            std::copy(packet.input.begin(), packet.input.end(), inputs[j].bytes.begin() + src_offset);
        }
        for (size_t dst_offset : {0, 1, 16, 31, 63}) {
            Byte *dst = output.bytes.data() + dst_offset;
            for (const auto &arm : arms) {
                std::fill(output.bytes.begin(), output.bytes.end(), 0xbd);
                Word written = 73;
                const Byte *first = inputs[0].bytes.data() + src_offset;
                bench::require(!arm.call(first, size - 1, dst, capacity, parameter, &written) &&
                               !arm.call(first, size, dst, capacity - 1, parameter, &written) && written == 73 &&
                               std::all_of(output.bytes.begin(), output.bytes.end(), [](Byte b){return b == 0xbd;}),
                               "refusal changed an output");
                for (size_t j = 0; j < packets.size(); ++j) {
                    bench::require(arm.call(inputs[j].bytes.data() + src_offset, size, dst, capacity,
                                            parameter, &written) && written == capacity &&
                                   std::equal(packets[j].output.begin(), packets[j].output.end(), dst),
                                   "complete output differs from the registered workload");
                }
                bench::require(std::all_of(output.bytes.begin(), output.bytes.begin() + dst_offset,
                                           [](Byte b){return b == 0xbd;}) &&
                               std::all_of(dst + capacity, output.bytes.data() + output.bytes.size(),
                                           [](Byte b){return b == 0xbd;}), "placement guard changed");
            }
            for (Word block = 0; block < blocks; ++block) {
                const Word seed = 718901 + 137 * block;
                Word expected = 0;
                for (size_t a = 0; a < arms.size(); ++a) {
                    const auto &arm = arms[(a + block) % arms.size()];
                    Word written = 0;
                    const size_t frame_mask = packets.size() - 1;
                    auto sample = bench::measure({shape, calls, seed}, [&](Word i) {
                        const Byte *src = inputs[(seed + i) & frame_mask].bytes.data() + src_offset;
                        arm.call(src, size, dst, capacity, parameter, &written);
                        return written + dst[(seed + i) % capacity];
                    });
                    if (a == 0) expected = sample.checksum;
                    bench::require(sample.checksum == expected, "timed bytes differ");
                    std::cout << src_offset << '\t' << dst_offset << '\t' << block << '\t' << arm.label
                              << '\t' << sample.nanoseconds << '\t' << calls << '\t' << sample.checksum << '\n';
                }
            }
        }
    }
}
}
int main(int argc, char **argv) {
    if (argc < 7 || (argc - 4) % 3) return 2;
    try {
        std::vector<Arm> arms;
        for (int i = 4; i < argc; i += 3) arms.push_back(load(argv[i], argv[i + 1], argv[i + 2]));
        run(argv[1], std::stoull(argv[2]), std::stoull(argv[3]), arms);
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n'; return 1;
    }
}
