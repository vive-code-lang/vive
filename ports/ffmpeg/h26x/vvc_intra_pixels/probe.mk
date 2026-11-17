vvc_pixels_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

vvc-intra-pixels-probe: $(vvc_pixels_probe) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$(vvc_pixels_probe)" -o vvc-intra-pixels-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-intra-pixels-probe.o $(FF_EXTRALIBS))
