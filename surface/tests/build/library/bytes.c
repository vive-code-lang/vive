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
uint8_t data[]={91,128,92},before[3];memcpy(before,data,sizeof data);
struct VIVE_RESULT a=VIVE_FN(data+1,1);CHECK(a.ok && a.out_v0==128);
CHECK(memcmp(data,before,sizeof data)==0);a=VIVE_FN(0,0);CHECK(!a.ok);
return 0;
}
