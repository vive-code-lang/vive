#include "vive_entry.h"
#define CHECK(x) do {if (!(x)) return __LINE__;} while(0)
int main(void) {
  struct vive_entry_result x=vive_entry(0);CHECK(x.ok && x.out_v0==42);
  x=vive_entry(1);CHECK(x.ok && x.out_v0==44);
  x=vive_entry(30);CHECK(!x.ok);
  x=vive_entry(101);CHECK(!x.ok);
  return 0;
}
