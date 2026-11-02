#include "bench.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <dlfcn.h>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = std::uint8_t;
using Word = std::uint64_t;
using Search = bool (*)(const Byte*, std::size_t, const Byte*, std::size_t, Byte*, std::size_t,
                        Word, Word, Word, Word, Word, Word*);

struct Library {
    void* handle;
    void* base;
    Search search;

    explicit Library(const char* file) : handle(dlopen(file, RTLD_NOW | RTLD_LOCAL)) {
        if (!handle) throw std::runtime_error(dlerror());
        search = reinterpret_cast<Search>(dlsym(handle, "vive_bench_std_primitive_utf8_search"));
        if (!search) throw std::runtime_error(dlerror());
        Dl_info info{};
        dladdr(reinterpret_cast<void*>(search), &info);
        base = info.dli_fbase;
    }
    ~Library() { dlclose(handle); }
};

struct Frame {
    std::vector<Byte> text, pattern, output;
    Word begin, end, pattern_begin, pattern_end, operation, result;
};

static Frame checked;
static Search capture_source;

static bool capture(const Byte* text, std::size_t size, const Byte* pattern, std::size_t pattern_size,
                    Byte* output, std::size_t capacity, Word begin, Word end, Word pattern_begin,
                    Word pattern_end, Word operation, Word* result) {
    const bool ok = capture_source(text, size, pattern, pattern_size, output, capacity,
                                   begin, end, pattern_begin, pattern_end, operation, result);
    checked = {{text, text + size}, {pattern, pattern + pattern_size}, {output, output + capacity},
               begin, end, pattern_begin, pattern_end, operation, *result};
    return ok;
}

struct Buffer {
    std::vector<Byte> storage;
    Byte* data;
    Buffer(const std::vector<Byte>& bytes, std::size_t offset) : storage(bytes.size() + 8192) {
        const auto page = (reinterpret_cast<std::uintptr_t>(storage.data()) + 4095) & ~std::uintptr_t(4095);
        data = reinterpret_cast<Byte*>(page + offset);
        std::copy(bytes.begin(), bytes.end(), data);
    }
};

int main(int argc, char** argv) {
    if (argc != 10) throw std::runtime_error("expected seed oracle arm0 arm1 mapping first calls blocks offset");
    const Word seed = std::stoull(argv[1]);
    {
        Library oracle(argv[2]);
        capture_source = oracle.search;
        // The registered workload independently grades every offset, length and unused output byte.
        bench::exercise(reinterpret_cast<void*>(&capture), {"matches-empty-unicode", 0, seed});
    }
    const char* files[] = {argv[3], argv[4]};
    const bool remap = std::string(argv[5]) == "remap";
    const int first = std::stoi(argv[6]), calls = std::stoi(argv[7]), blocks = std::stoi(argv[8]);
    const auto offset = std::stoul(argv[9]);
    Buffer text(checked.text, offset), pattern(checked.pattern, offset), output(checked.output, offset);
    std::array<std::unique_ptr<Library>, 2> libraries;
    if (!remap) {
        libraries[first] = std::make_unique<Library>(files[first]);
        libraries[1-first] = std::make_unique<Library>(files[1-first]);
    }
    Word result = 0;
    for (int block = 0; block < blocks; ++block) {
        for (int position = 0; position < 2; ++position) {
            const int arm = position ^ ((block + seed) & 1);
            if (remap) libraries[arm] = std::make_unique<Library>(files[arm]);
            const auto& library = *libraries[arm];
            auto call = [&] {
                return library.search(text.data, checked.text.size(), pattern.data, checked.pattern.size(),
                                      output.data, checked.output.size(), checked.begin, checked.end,
                                      checked.pattern_begin, checked.pattern_end, checked.operation, &result);
            };
            std::memset(output.data, 0xa5, checked.output.size());
            for (int i = 0; i < 64; ++i) call();
            const auto start = std::chrono::steady_clock::now();
            for (int i = 0; i < calls; ++i) call();
            const auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(
                std::chrono::steady_clock::now() - start).count();
            if (result != checked.result || !std::equal(checked.output.begin(), checked.output.end(), output.data))
                throw std::runtime_error("search result frame changed");
            std::printf("%d,%d,%d,%lld,%d,%p,%p,%p,%p,%p,%llu\n", block, position, arm,
                        static_cast<long long>(ns), calls, text.data, pattern.data, output.data,
                        library.base, reinterpret_cast<void*>(library.search),
                        static_cast<unsigned long long>(result));
            if (remap) libraries[arm].reset();
        }
    }
}
