// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <dlfcn.h>
#include <iostream>
#include <vector>

// Keep one workload, provider and library mapping for all positions in a cohort.
int main(int argc, char **argv) {
    try {
        void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
        if (!library) throw std::runtime_error(dlerror());
        std::vector<void *> workers;
        for (int i = 3; i < argc; ++i) {
            void *symbol = dlsym(library, argv[i]);
            if (!symbol) throw std::runtime_error(dlerror());
            std::cout << reinterpret_cast<std::uintptr_t>(symbol) << ' ';
            workers.push_back(symbol);
        }
        std::cout << '\n';
        std::size_t worker;
        std::uint64_t calls, seed;
        while (std::cin >> worker >> calls >> seed) {
            const auto result = bench::exercise(workers.at(worker), {argv[2], calls, seed});
            std::cout << result.nanoseconds << ' ' << result.checksum << '\n';
        }
        dlclose(library);
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}

