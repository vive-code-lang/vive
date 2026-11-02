#include "views.hpp"
#include "packet_read.h"
using namespace format;
extern "C" bool cpp_format_packet_read(Word io,Word packet,Word size,Word corrupt,Word *result){
    if(!admit(out(result)))return false;Word status=0,flags=0;
    if(!ff_vive_packet_read(io,packet,size,&status,&flags) || !ff_vive_packet_publish(packet,flags&~corrupt,0))return false;
    *result=status;return true;
}
