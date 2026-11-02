#include "bench.hpp"
#include "packet_host.h"
#include <dlfcn.h>
using Word=std::uint64_t;
using Kernel=bool (*)(Word,Word,Word *);
using Snapshot=void (*)(ShellStats *,Word);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    Dl_info location{}; require(dladdr(symbol,&location)!=0,"missing host library");
    void *lib=dlopen(location.dli_fname,RTLD_NOW | RTLD_LOCAL);
    void *inspect=dlsym(lib,"format_shell_fixture");
    if (!inspect) inspect=dlsym(lib,"rust_shell_fixture");
    require(inspect!=nullptr,"missing shell observation");
    const auto snapshot=reinterpret_cast<Snapshot>(inspect);
    const Word selected=s.shape=="audio" ? 1 : UINT64_MAX;
    Word result=0, count=0, digest=0;
    for (Word cycle=0;cycle<10;++cycle) for (Word phase=0;phase<11;++phase) {
        const Word stream=phase ? 1 : 0;
        if (selected!=UINT64_MAX && selected!=stream) continue;
        const Word pts=phase ? (cycle*10+phase-1)*4 : cycle*40;
        digest+=count++ + 3*stream + 12*pts + 11*(phase ? 4 : 40) + 13*(phase ? 256 : 1536) + 17;
    }
    ShellStats stats{};
    snapshot(&stats,UINT64_MAX);
    require(kernel(selected,UINT64_MAX,&result) && result==count,"incorrect selected row count");
    snapshot(&stats,17);
    require(stats.allocs==1 && stats.frees==1 && stats.reads==110 && stats.unrefs==110 &&
            stats.rows==count && stats.digest==digest,"incorrect packet lifetime or row");
    result=73;
    require(!kernel(selected,UINT64_MAX,&result) && result==73,"read failure published a count");
    snapshot(&stats,UINT64_MAX);
    require(stats.allocs==1 && stats.frees==1 && stats.reads==17 && stats.unrefs==17,"read failure leaked a shell");
    require(kernel(selected,0,&result) && result==0,"zero row limit refused");
    snapshot(&stats,UINT64_MAX);
    require(!stats.allocs && !stats.frees && !stats.reads,"zero row limit allocated");
    dlclose(lib);
    return measure(s,[&](Word) { const bool ok=kernel(selected,UINT64_MAX,&result); return result+ok; });
}
