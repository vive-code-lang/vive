#include "views.hpp"
#include "packet_job.h"
using namespace format;
extern "C" bool cpp_format_avc(const Byte *src,std::size_t n,Word width,Word job,Word state,
                               Word sps,Word pps,Word *changed,Word *total) {
    if (!admit(read(src,n),out(changed),out(total)) || !n || width<1 || width>4) return false;
    bool saved_s=false, saved_p=false;
    Word used=0; state&=7;
    for (std::size_t pos=0;pos<n;) {
        if (width>n-pos) return false;
        Word size=0;
        for (Word i=0;i<width;++i) size=(size<<8) | src[pos++];
        if (size>n-pos) return false;
        if (size) {
            const unsigned kind=src[pos]&31, second=pos+1<n ? src[pos+1] : 0;
            if (kind==7 || kind==8) {
                bool &saved=kind==7 ? saved_s : saved_p;
                if (!ff_vive_annexb_save(job,kind,!saved,pos,size)) return false;
                saved=true;
            } else if (!saved_s && !saved_p) {
                if (kind==6 && second==0 && !(state&6)) {
                    if (sps) { used+=sps; state|=2; }
                    if (pps) { used+=pps; state|=4; }
                } else if (kind==5 && ((state&1) || (second&128))) {
                    state|=1;
                    if (!(state&4)) {
                        if (state&2) used+=pps;
                        else { used+=sps+pps; state&=~Word(1); }
                    }
                } else if (kind==1) state=1;
                used+=size+(used ? 3 : 4);
            }
        }
        pos+=size;
    }
    *changed=saved_s||saved_p; *total=used; return true;
}
