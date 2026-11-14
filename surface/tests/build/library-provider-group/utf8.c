#include <stdint.h>
#include <string.h>
#include "vive_validate.h"
#include "vive_window.h"
#include "vive_valid.h"
#define CHECK(x) do {if (!(x)) return __LINE__;} while(0)
int main(void) {
  uint8_t good[]={0xc2,0x80},truncated[]={0xe2,0x82},overlong[]={0xc0,0x80};
  uint8_t good_before[2],truncated_before[2],overlong_before[2];
  memcpy(good_before,good,2);memcpy(truncated_before,truncated,2);memcpy(overlong_before,overlong,2);
  struct vive_validate_result v=vive_validate(good,2);
  CHECK(v.ok && v.out_v0==0 && v.out_v1==2 && v.out_v2==0);
  v=vive_validate(truncated,2);CHECK(v.ok && v.out_v0==1 && v.out_v1==0 && v.out_v2==0);
  v=vive_validate(overlong,2);CHECK(v.ok && v.out_v0==1 && v.out_v1==0 && v.out_v2==1);
  struct vive_valid_result b=vive_valid(good,2);CHECK(b.ok && b.out_v0==1);
  b=vive_valid(truncated,2);CHECK(b.ok && b.out_v0==0);
  b=vive_valid(overlong,2);CHECK(b.ok && b.out_v0==0);
  uint8_t carrier[]={0xff,0xc2,0x80,0xff},before[4];memcpy(before,carrier,4);
  struct vive_window_result w=vive_window(carrier,4,1,3);
  CHECK(w.ok && w.out_v0==0 && w.out_v1==2 && w.out_v2==0);
  uint8_t bounds[]={0x41,0x42};
  w=vive_window(bounds,2,2,1);CHECK(!w.ok);
  w=vive_window(bounds,2,0,3);CHECK(!w.ok);
  CHECK(memcmp(good,good_before,2)==0 && memcmp(truncated,truncated_before,2)==0);
  CHECK(memcmp(overlong,overlong_before,2)==0 && memcmp(carrier,before,4)==0);
  CHECK(bounds[0]==0x41 && bounds[1]==0x42);
  return 0;
}
