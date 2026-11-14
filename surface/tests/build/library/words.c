#include <stdint.h>
#include <string.h>
#ifndef VIVE_HEADER
#define VIVE_HEADER "vive_entry.h"
#endif
#ifndef VIVE_FN
#define VIVE_FN vive_entry
#endif
#ifndef VIVE_RESULT
#define VIVE_RESULT vive_entry_result
#endif
#include VIVE_HEADER
#define CHECK(x) do {if (!(x)) return __LINE__;} while(0)
int main(void) {
uint64_t data[]={91,1,2,3,92},before[5];memcpy(before,data,sizeof data);
struct VIVE_RESULT a=VIVE_FN(data+1,3);CHECK(a.ok && a.out_v0==6);
CHECK(memcmp(data,before,sizeof data)==0);
a=VIVE_FN(0,0);CHECK(a.ok && a.out_v0==0);
uint64_t overflow[]={UINT64_MAX,1};a=VIVE_FN(overflow,2);CHECK(!a.ok);
CHECK(overflow[0]==UINT64_MAX && overflow[1]==1);
return 0;
}
