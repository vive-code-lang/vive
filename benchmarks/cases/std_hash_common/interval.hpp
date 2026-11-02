#pragma once
#include "history.hpp"
#include <dlfcn.h>

namespace hash_bench {
class ClearInterval {
    void *library_;
    void (*reset_)();
    Word (*read_)(Word *);
public:
    explicit ClearInterval(void *kernel) {
        Dl_info info;
        bench::require(dladdr(kernel, &info) != 0, "cannot locate clear interval provider");
        library_ = dlopen(info.dli_fname, RTLD_NOW | RTLD_LOCAL);
        bench::require(library_ != nullptr, "cannot open clear interval provider");
        reset_ = reinterpret_cast<void (*)()>(dlsym(library_, "hash_bench_reset"));
        read_ = reinterpret_cast<Word (*)(Word *)>(dlsym(library_, "hash_bench_read"));
        if (!reset_) {
            reset_ = reinterpret_cast<void (*)()>(dlsym(library_, "rust_hash_bench_reset"));
            read_ = reinterpret_cast<Word (*)(Word *)>(dlsym(library_, "rust_hash_bench_read"));
        }
        bench::require(reset_ && read_, "clear interval provider lacks timing functions");
    }
    ClearInterval(const ClearInterval &) = delete;
    ~ClearInterval() { dlclose(library_); }

    template<class Operation>
    bench::Sample measure(const bench::Settings &s, Operation operation) const {
        Word intervals;
        reset_();
        operation(0);
        read_(&intervals);
        bench::require(intervals == 1, "history must bracket exactly one clear region");
        if (!s.calls) return {0, 0};
        Word checksum = 0;
        for (Word i = 0; i < std::min<Word>(s.calls, 64); ++i) checksum += operation(i);
        reset_();
        for (Word i = 0; i < s.calls; ++i) checksum += operation(i);
        Word elapsed = read_(&intervals);
        bench::require(intervals == s.calls, "clear interval count disagrees with timed calls");
        return {elapsed, checksum};
    }
};
} // namespace hash_bench
