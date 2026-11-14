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
struct VIVE_RESULT a=VIVE_FN(4);CHECK(a.ok && a.out_v0==5);
a=VIVE_FN(10);CHECK(!a.ok);a=VIVE_FN(11);CHECK(!a.ok);
return 0;
}
