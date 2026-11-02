// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstdio>
#include <cstdlib>
#include <dlfcn.h>
#include <stdexcept>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

#ifndef VIVE_PLACEMENT_ARMS
#define VIVE_PLACEMENT_ARMS "before", "after", "repair"
#endif

struct Variant { std::string arm; unsigned offset; void *fn; };

int main(int argc, char **argv) {
    if (argc < 5 || argc > 6) return 1;
    const bool smoke = argc == 6;
    const std::string kernel = argv[2];
    const std::string shape = argv[3];
    const auto calls = std::stoull(argv[4]);
    std::vector<Variant> variants;
    for (unsigned pad : {0, 16, 32, 48}) {
        for (const char *arm : {VIVE_PLACEMENT_ARMS}) {
            std::string path = std::string(argv[1]) + "/" + arm + "-" + std::to_string(pad) + ".so";
            auto h = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
            if (!h) throw std::runtime_error(dlerror());
            auto fn = dlsym(h, ("vive_bench_" + kernel).c_str());
            bench::require(fn && reinterpret_cast<std::uintptr_t>(fn) % 64 == pad, "entry alignment");
            variants.push_back({arm, pad, fn});
        }
    }
    static char stdout_buffer[65536];
    setvbuf(stdout, stdout_buffer, _IOFBF, sizeof stdout_buffer);
    for (unsigned block = 0; block < (smoke ? 1u : 24u); ++block) {
        const std::uint64_t seed = block < 12 ? 20261102 : 7112026;
        for (unsigned pos = 0; pos < variants.size(); ++pos) {
            const auto order = block < 12 ? pos : unsigned(variants.size() - 1 - pos);
            const auto &variant = variants[(block + order) % variants.size()];
            int channel[2];
            if (pipe(channel)) throw std::runtime_error("pipe");
            auto child = fork();
            if (child < 0) throw std::runtime_error("fork");
            if (!child) {
                close(channel[0]);
                auto sample = bench::exercise(variant.fn, {shape, calls, seed});
                _exit(write(channel[1], &sample, sizeof sample) == sizeof sample ? 0 : 2);
            }
            close(channel[1]);
            bench::Sample sample{};
            const auto size = read(channel[0], &sample, sizeof sample);
            close(channel[0]);
            int status;
            waitpid(child, &status, 0);
            bench::require(size == sizeof sample && WIFEXITED(status) && WEXITSTATUS(status) == 0,
                           "workload child failed");
            printf("%s\t%s\t%u\t%u\t%s\t%llu\t%llu\t%llu\n", kernel.c_str(), shape.c_str(), variant.offset,
                   block, variant.arm.c_str(), (unsigned long long)sample.nanoseconds,
                   (unsigned long long)calls, (unsigned long long)sample.checksum);
        }
    }
}
