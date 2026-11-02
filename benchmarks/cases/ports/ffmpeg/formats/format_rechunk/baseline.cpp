#include "views.hpp"
#include <algorithm>
using namespace format;
extern "C" bool cpp_format_rechunk(Word incoming,Word staged,Word target,Word *action,Word *bytes){
    if(!admit(out(action),out(bytes)))return false;
    if(!incoming){*action=0;*bytes=0;}else if(staged){*action=2;*bytes=std::min(incoming,target-staged);}
    else if(incoming<target){*action=1;*bytes=incoming;}else if(incoming>target){*action=3;*bytes=target;}else{*action=4;*bytes=incoming;}return true;
}
