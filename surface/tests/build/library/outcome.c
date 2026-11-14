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
struct VIVE_RESULT a=VIVE_FN(0);CHECK(a.ok && a.out_v0==0 && a.out_v1==0);
a=VIVE_FN(7);CHECK(a.ok && a.out_v0==1 && a.out_v1==7);
a=VIVE_FN(10);CHECK(!a.ok);
return 0;
}
