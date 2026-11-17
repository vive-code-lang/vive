avc_ps_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

avc-ps-probe: $(avc_ps_probe) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -c "$(avc_ps_probe)" -o $@.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) $@.o $(FF_EXTRALIBS))
