/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/common.h"
#include "vive_logging.h"

static void compare(const uint8_t *input, size_t size, size_t room)
{
    uint16_t stock[1024], checked[1024];
    const uint8_t *q = input;
    uint64_t at = 0;
    while (*q) {
        uint16_t *out = stock;
        uint32_t count = 0;
        memset(stock,0x5d,sizeof(stock)); memset(checked,0x5d,sizeof(checked));
        while (*q && count + 1 < room) {
            uint32_t ch;
            uint16_t tmp;
            GET_UTF8(ch, *q ? *q++ : 0, ch=0xfffd; goto append;)
append:
            PUT_UTF16(ch, tmp, *out++ = tmp; count++;)
        }
        uint64_t end, units;
        if (!vive_avlog_utf16(input,size,(uint8_t *)checked,room*2,at,&end,&units)) {
            fprintf(stderr,"UTF-16 conversion refused byte %llu of %zu with room for %zu units\n",
                    (unsigned long long)at,size,room); abort();
        }
        assert(end==(uint64_t)(q-input) && units==count);
        assert(!memcmp(stock,checked,sizeof(stock))); at=end;
    }
}
int main(void)
{
    uint8_t input[4102];
    const uint8_t pattern[] = {0x61,0xc0,0x80,0x71,0xc3,0xb8,0xed,0xa0,0x80,0xf0,0x9f,0x90,0xa3,
                               0xfe,0xff,0x81,0xc1,0x71,0xf8,0x88,0x80,0x80,0x80,0xfc,0xa0,0x80,0x80,0x80,0x80};
    for(size_t i=0;i<sizeof(input)-1;i++) input[i]=pattern[i%sizeof(pattern)];
    input[sizeof(input)-1]=0;
    size_t data=sizeof(input)-1;
    for(size_t room=2;room<18;room++) compare(input,data,room);
    compare(input,data,1024);
    for(size_t n=1;n<=sizeof(pattern);n++) {
        uint8_t single[sizeof(pattern)+1];memcpy(single,pattern,n);single[n]=0;compare(single,n,3);
    }
    puts("UTF-16 chunk contents, guard bytes and input positions matched");
    return 0;
}
