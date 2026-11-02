#pragma once
#include "views.hpp"
#include <string_view>
namespace format::subtitle {
inline bool field(std::string_view s,Word max,bool follows,std::size_t &at,Word &value,Word &effect){
    auto space=[](unsigned c){return c==32 || (c>=9&&c<=13);};
    while(at<s.size() && space(static_cast<unsigned char>(s[at])))++at;
    if(at==s.size() || !s[at]){effect=1;return false;}
    bool neg=s[at]=='-';if(neg || s[at]=='+')++at;
    if(at==s.size() || s[at]<'0' || s[at]>'9')return false;
    Word v=0;bool overflow=false;
    while(at<s.size() && s[at]>='0' && s[at]<='9'){
        Word d=s[at++]-'0';if(v>max/10 || (v==max/10 && d>max%10))overflow=true;
        if(!overflow)v=v*10+d;
    }
    if(overflow){v=max;if(!follows || (at<s.size() && s[at]))effect=2;}
    else if(neg)v=(Word(0)-v)&max;
    value=(Word(std::uint32_t(v))^0x80000000u)-0x80000000u;return true;
}
inline bool clock(std::string_view s,Word max,bool probe,std::size_t &consumed,Word &begin,Word &duration,Word &effect){
    std::size_t at=0,width[2]={};Word stamp[2]={};
    const char separators[]={':',':','.',',',':',':','.'};
    for(unsigned i=0;i<8;++i){const auto start=at;Word v=0;if(!field(s,max,i!=7 || probe,at,v,effect))return false;
        unsigned side=i/4;if(i%4==3){width[side]=at-start;Word scale=width[side]==1?100:width[side]==2?10:1;stamp[side]=stamp[side]*1000+v*scale;}
        else stamp[side]=stamp[side]*60+v;
        if(i<7 && (at==s.size() || s[at++]!=separators[i]))return false;
    }
    if(!probe && (width[0]>3 || width[1]>3))return false;consumed=at;begin=stamp[0];
    duration=(Word(std::uint32_t(stamp[1]-begin))^0x80000000u)-0x80000000u;return true;
}
}
