#include "../map-filter/items.hpp"
#include <cstring>

using Word=std::uint64_t;
static void assign(Word& item,Word head){item=head;}
static void assign(Owner& item,Word head){item.data[0]=head;item.data[1]=head^90;}
static bool write(std::uint8_t *out,std::size_t cap,std::size_t i,Word value){
    if(i>=cap/8)return false;
    std::memcpy(out+8*i,&value,8);
    return true;
}
template<bool keys>
static bool edit_region(Map& table,std::uint8_t *out,std::size_t cap,Word n,Word salt,Word limit,Word change,Word& seen){
    auto it=table.begin();
    auto left=table.size();
    while(left==n-seen){
        if(seen==limit || it==table.end())return true;
        const auto id=tag(it->second)^256;
        if constexpr(keys) if(tag(it->first)!=((id<<6)|salt))return false;
        if(!write(out,cap,seen,id))return false;
        if(change==1)assign(it->second,id^512);
        if(change==2)it->second=Item(id^512);
        ++it;++seen;--left;
    }
    return false;
}
extern "C" __attribute__((noinline)) bool edit_keys(Map& table,std::uint8_t *out,std::size_t cap,
        Word n,Word salt,Word limit,Word change,Word& seen){
    return edit_region<true>(table,out,cap,n,salt,limit,change,seen);
}
extern "C" __attribute__((noinline)) bool edit_values(Map& table,std::uint8_t *out,std::size_t cap,
        Word n,Word salt,Word limit,Word change,Word& seen){
    return edit_region<false>(table,out,cap,n,salt,limit,change,seen);
}
extern "C" bool vive_edited(std::uint8_t *out,std::size_t bytes,Word cap,Word n,Word salt,
        Word limit,Word mode,Word change,Word *result){
    Map table;
    table.reserve(cap);
    for(Word i=0;i<n;++i)table.emplace(Item((i<<6)|salt),Item(i^256));
    Word seen=0;
    bool ok=mode ? edit_values(table,out,bytes,n,salt,limit,change,seen) :
                   edit_keys(table,out,bytes,n,salt,limit,change,seen);
    if(!ok)return false;
    for(auto& [k,v]:table){
        auto key=tag(k),id=key>>6;
        if((key&63)!=salt || id>=n || !write(out,bytes,n+id,tag(v)))return false;
    }
    *result=seen;
    return true;
}
