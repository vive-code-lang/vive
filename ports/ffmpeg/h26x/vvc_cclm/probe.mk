vvc_cclm_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

vvc-cclm-probe: $(vvc_cclm_probe) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$(vvc_cclm_probe)" -o vvc-cclm-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-cclm-probe.o $(FF_EXTRALIBS))
