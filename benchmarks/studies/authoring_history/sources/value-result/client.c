/* Call public pointer and by-value roots plus embedded forms from separate source groups. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "vive_direct_value.h"
#include "embedded.h"

bool vive_direct_pointer(const uint8_t *, size_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

static void check_record(const uint8_t *wire, size_t size, bool ok, const uint64_t wanted[8])
{
    uint64_t direct[8], local[8];
    for (int i = 0; i < 8; ++i)
        direct[i] = local[i] = UINT64_MAX - i;
    assert(vive_direct_pointer(wire, size, &direct[0], &direct[1], &direct[2], &direct[3],
                               &direct[4], &direct[5], &direct[6], &direct[7]) == ok);
    assert(vive_local_record_ptr(wire, size, &local[0], &local[1], &local[2], &local[3],
                                 &local[4], &local[5], &local[6], &local[7]) == ok);
    struct vive_direct_value_result r = vive_direct_value(wire, size);
    struct vive_local_record_result s = vive_local_record(wire, size);
    assert(r.ok == ok && s.ok == ok);
    const uint64_t returned[] = {r.out_profile, r.out_level, r.out_tier, r.out_depth,
                                 r.out_mono, r.out_chroma_x, r.out_chroma_y, r.out_position};
    const uint64_t embedded[] = {s.out_profile, s.out_level, s.out_tier, s.out_depth,
                                 s.out_mono, s.out_chroma_x, s.out_chroma_y, s.out_position};
    for (int i = 0; i < 8; ++i) {
        assert(direct[i] == (ok ? wanted[i] : UINT64_MAX - i));
        assert(local[i] == direct[i]);
        assert(returned[i] == (ok ? wanted[i] : 0));
        assert(embedded[i] == returned[i]);
    }
}

int main(void)
{
    uint8_t low[] = {0x81,0,1,0}, all[] = {0x81,0xa3,0xe5,0xf1,0xa5}, main10[] = {0x81,0x3f,0x5b,0};
    const uint64_t low_fields[] = {0,0,0,8,0,0,0,1}, all_fields[] = {5,3,1,12,0,0,1,1};
    const uint64_t ten_fields[] = {1,31,0,10,1,1,0,3};
    check_record(low,4,true,low_fields);
    check_record(all,4,true,all_fields);
    check_record(all,5,true,all_fields);
    check_record(main10,4,true,ten_fields);
    check_record(NULL,0,false,NULL);
    for (size_t len=1; len<4; ++len)
        check_record(all,len,false,NULL);
    low[0] = 0x80;
    check_record(low,4,false,NULL);
    const uint64_t seeds[] = {0,1,0x8000000000000000ULL,UINT64_MAX-1,UINT64_MAX};
    for (size_t i=0; i<sizeof seeds/sizeof *seeds; ++i) {
        uint64_t words[] = {3,4,5}, seed=seeds[i];
        struct vive_local_three_result three = vive_local_three(seed);
        assert(vive_local_three_ptr(seed,words,words+1,words+2));
        assert(three.ok && three.out_a==seed && three.out_b==seed+1 && three.out_c==seed+2);
        assert(words[0]==three.out_a && words[1]==three.out_b && words[2]==three.out_c);
        assert(!vive_local_three_ptr(seed,words,words+1,words));
        assert(words[0]==three.out_a && words[1]==three.out_b && words[2]==three.out_c);
    }
    puts("four valid AV1 records, five refusals, eight fields, four real ABI calls per record; five edge words and pointer alias refusals");
    return 0;
}
