#include <stdio.h>
#include <gmp.h>
/* b is independently certified by recursive Lucas certificates in crosscheck.py. */
int main(void) {
  mpz_t b,p,x,t,a;
  mpz_inits(b,p,x,t,a,NULL);
  while (gmp_scanf("%Zd",b)==1) {
    if(mpz_cmp_ui(b,137)<=0 || mpz_even_p(b)) return 2;
    mpz_pow_ui(t,b,127);
    mpz_mul_ui(p,t,2);mpz_add_ui(p,p,1);
    mpz_sub_ui(a,p,4);
    mpz_powm(x,a,t,p);
    mpz_add_ui(x,x,1);
    if(mpz_cmp(x,p))return 3;
    mpz_divexact(t,t,b);
    mpz_mul_ui(t,t,2);
    mpz_powm(x,a,t,p);
    if(mpz_cmp_ui(x,1)==0)return 4;
    gmp_printf("%Zd OK\n",b);
    fflush(stdout);
  }
  mpz_clears(b,p,x,t,a,NULL);
  return 0;
}
