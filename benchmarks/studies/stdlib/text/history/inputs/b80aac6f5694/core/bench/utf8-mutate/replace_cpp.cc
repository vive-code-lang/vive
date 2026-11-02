#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>
#include <string_view>

extern "C" bool text_meter(std::uint64_t,std::uint64_t);

static bool boundary(std::string_view text,std::size_t index) {
    return index==text.size() || (index<text.size() && (static_cast<unsigned char>(text[index])&0xc0)!=0x80);
}
template<bool check_utf8, bool insert>
static void edit(std::string& text,std::size_t first,std::size_t stop,std::string_view donor) {
    text_meter(1,0);
    if constexpr(check_utf8) {
        if (!boundary(text,first) || (!insert && (first>stop || !boundary(text,stop))))
            throw std::out_of_range("UTF-8 destination boundary");
    }
    if constexpr(insert) text.insert(first,donor);
    else text.replace(first,stop-first,donor);
    text_meter(0,0);
}

extern "C" void cpp_replace(const char *raw,std::size_t n,const char *donor,std::size_t m,
                            unsigned char *out,std::size_t extent,std::size_t spare,std::size_t lo,
                            std::size_t hi,std::size_t first,std::size_t stop,bool insert,bool utf8) {
    std::string dest(raw,n), source(donor,m);
    if(spare)dest.reserve(dest.size()+spare);
    assert(first<=stop && boundary(source,first) && boundary(source,stop));
    std::string_view part=std::string_view(source).substr(first,stop-first);
    if(insert) {
        if(utf8)edit<true,true>(dest,lo,hi,part);
        else edit<false,true>(dest,lo,hi,part);
    }else{
        if(utf8)edit<true,false>(dest,lo,hi,part);
        else edit<false,false>(dest,lo,hi,part);
    }
    const std::array<std::uint64_t,5> fields{0,dest.size(),dest.capacity(),source.size(),part.size()};
    assert(extent>=sizeof fields+dest.size()+source.size()+part.size());
    std::memcpy(out,fields.data(),sizeof fields);out+=sizeof fields;
    for(std::string_view bytes:{std::string_view(dest),std::string_view(source),part}){
        std::memcpy(out,bytes.data(),bytes.size());out+=bytes.size();
    }
}
