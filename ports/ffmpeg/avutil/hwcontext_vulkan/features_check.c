/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#ifndef VIVE_VK_BACKEND_SOURCE
#define VIVE_VK_BACKEND_SOURCE "libavutil/hwcontext_vulkan.c"
#endif
#include VIVE_VK_BACKEND_SOURCE
static void emit(const void *p,size_t n) { if (fwrite(p,1,n,stdout)!=n) abort(); }
int main(void)
{
    VulkanDevicePriv priv={0};
    AVHWDeviceContext device={.hwctx=&priv};
    for (unsigned pick=0;pick<130;pick++) {
        VulkanDeviceFeatures features={0};
        uint64_t bit=UINT64_C(1)<<(pick & 63);
        priv.vkctx.extensions=pick==128 ? 0 : pick==129 ? ~UINT64_C(0) : pick<64 ? bit : ~bit;
        device_features_init(&device,&features);
        VkBaseOutStructure *v=(VkBaseOutStructure *)&features.device;
        while (v) {
            int64_t offset=(uint8_t *)v-(uint8_t *)&features;
            emit(&offset,sizeof(offset)); emit(&v->sType,sizeof(v->sType)); v=v->pNext;
        }
        uint64_t end=UINT64_MAX; emit(&end,sizeof(end));
    }
    for(int n=0;n<3;n++) {
        VulkanDeviceFeatures src,dst;
        for(size_t i=0;i<sizeof(src);i++) ((uint8_t *)&src)[i]=(uint8_t)(i*17+31*n);
        memset(&dst,0x81+n,sizeof(dst));
        device_features_copy_needed(&dst,&src); emit(&dst,sizeof(dst));
    }
    return 0;
}
