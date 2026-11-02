#include <cstdlib>
#include <cstddef>
#include <cstdint>
#include <new>
#include <vector>
extern "C" void *data_resize(void *, std::size_t);
extern "C" void data_free(void *);

struct Buffer {
    void *value;
    explicit Buffer(void *p) : value(p) {}
    Buffer(Buffer const&) = delete;
    Buffer(Buffer&& other) noexcept : value(other.value) {other.value=nullptr;}
    ~Buffer() {if(value) data_free(value);}
};

static bool returned(std::uint64_t level,bool ok,std::uint64_t child,std::uint64_t* out) {
    if(ok) {*out=child+((level&1)?7:3); return true;}
    if(!(level&1)) {*out=1000; return true;}
    return false;
}

extern "C" bool cpp_direct(std::uint64_t depth,std::uint64_t* out) {
    if(depth==0) {*out=5; return true;}
    Buffer held(data_resize(nullptr,sizeof(std::uint64_t)));
    if(!held.value) return false;
    std::uint64_t child=0;
    bool ok=cpp_direct(depth-1,&child);
    return returned(depth,ok,child,out);
}

extern "C" bool cpp_iterative(std::uint64_t depth,std::uint64_t* out) {
    std::vector<Buffer> frames;
    std::uint64_t level=depth,value=5;
    bool ok=true;
    for(;level;--level) {
        Buffer held(data_resize(nullptr,sizeof(std::uint64_t)));
        if(!held.value) {ok=false;break;}
        try {frames.push_back(static_cast<Buffer&&>(held));}
        catch(std::bad_alloc const&) {ok=returned(level,false,0,&value);break;}
    }
    while(!frames.empty()) {
        frames.pop_back();
        ok=returned(++level,ok,value,&value);
    }
    if(ok) *out=value;
    return ok;
}
