"""Apply the original Clang four-byte vector control to only one issued VCR1 member."""
from reservation_products.sdk import command

BEFORE = 'L14: s10 = s9 ^ s8; goto L15;\nL15: s10 = s10 & UINT64_C(2155905152); goto L16;\nL16: s9 = s9 & UINT64_C(2139062143); goto L17;\nL17: s8 = s8 & UINT64_C(2139062143); goto L18;\nL18: (*a3) = s9 + s8; goto L19;\nL19: (*a3) = (*a3) ^ s10; goto L20;'
HELPER = 'typedef uint8_t vv_four_u8 __attribute__((vector_size(4)));\n\nstatic inline uint32_t vv_diagnostic_add_u8x4(uint32_t left, uint32_t right) {\n    vv_four_u8 a, b, result;\n    memcpy(&a, &left, sizeof(a));\n    memcpy(&b, &right, sizeof(b));\n    result = a + b;\n    uint32_t output;\n    memcpy(&output, &result, sizeof(output));\n    return output;\n}\n'


def lower(role,project,vendor,cc,log):
    code = (vendor/'vive_vcr1_row.c').read_text()
    if code.count(BEFORE)!=1:
        raise ValueError('the issued VCR1 row lacks the original four-byte addition')
    at = code.index('static inline bool vv_p_0(')
    code = code[:at]+HELPER+'\n'+code[at:]
    expression = 'vv_diagnostic_add_u8x4((uint32_t)s9, (uint32_t)s8)'
    if role=='vector-marker':
        expression += ' ^ UINT32_C(1)'
    directory = vendor/'vector-control'
    directory.mkdir(exist_ok=True)
    emitted = directory/'vive_vcr1_row.c'
    emitted.write_text(code.replace(BEFORE,'L14: (*a3) = '+expression+'; goto L20;'))
    obj = directory/'vive_vcr1_row.o'
    command([cc,'-std=c11','-O3','-fPIC','-I',project/'core/runtime','-include',
             project/'ports/ffmpeg/vcr1/vcr1_vive.h','-c',emitted,'-o',obj],vendor,log)
    command(['ar','rcs',vendor/'libvive_vcr1.a',obj],vendor,log)
