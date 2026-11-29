"""Check the auxiliary additive arcs for the actual ordered two-denominator congruence."""
from argparse import ArgumentParser
from cmath import exp
from math import ceil, comb, factorial, floor, gcd, log, pi, sin
import json

from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot


def kernel(product, top, length, residue):
    value = 0.
    for j in range(1,length+1):
        theta = pi*(residue-j)/product
        value += (2*(top-top//2) if theta==0 else
                  (sin((2*top+1)*theta)-sin((2*(top//2)+1)*theta))/sin(theta))
    return value/product


def arc_coefficients(n, cutoff, mu):
    if 2*cutoff**2>=n:
        raise ValueError("major arcs must be disjoint")
    result = [0.]*(n+1)
    for q in range(1,cutoff+1):
        divisors = [(d,d*mu[q//d]) for d in range(1,q+1) if q%d==0]
        width = cutoff/(q*n)
        for w in range(n+1):
            ramanujan = sum(v for d,v in divisors if w%d==0)
            result[w] += ramanujan*(2*width if not w else sin(2*pi*w*width)/(pi*w))
    return result


def check_completion():
    # A plateau obtained from six uniform densities; its transform is explicit.
    def cdf(x):
        if x<=0:
            return 0.
        if x>=6:
            return 1.
        return sum((-1)**j*comb(6,j)*max(0.,x-j)**6 for j in range(7))/factorial(6)
    def window(x):
        return cdf(6*(x+1.5)+3)-cdf(6*(x-1.5)+3)
    def sinc(x):
        return sin(pi*x)/(pi*x) if x else 1.
    def transform(x):
        return 3*sinc(3*x)*sinc(x/6)**6
    def character(p, power):
        generator = next(g for g in range(2,p) if len({pow(g,k,p) for k in range(p-1)})==p-1)
        table = [0j]*p
        for k in range(p-1):
            table[pow(generator,k,p)] = exp(2j*pi*(power*k%(p-1))/(p-1))
        return table
    b,d,omitted = 17,23,5
    left,right = character(b,3),character(d,7)
    F = b*d
    omega = [left[x%b]*right[x%d] for x in range(F)]
    gauss = sum(w.conjugate()*exp(2j*pi*x/F) for x,w in enumerate(omega))
    assert abs(abs(gauss)-F**0.5)<1e-11
    length = 113
    worst = 0.
    for alpha in (0.,1/17,0.231985,0.492173):
        direct = sum(omega[z%F].conjugate()*window(z/length)*exp(-2j*pi*alpha*z)
                     for z in range(-2*length,2*length+1) if z%omitted)
        completed = 0j
        for e,sign in ((1,1),(omitted,-1)):
            scale = length/e
            center = -alpha*e*F
            radius = 100*F/scale
            dual = sum(omega[k%F]*transform(scale*(alpha*e+k/F))
                       for k in range(ceil(center-radius),floor(center+radius)+1))
            completed += sign*omega[e].conjugate()*scale/F*gauss*dual
        worst = max(worst,abs(completed-direct))
    assert worst<1e-9
    return dict(primitive_conductor=F,omitted_prime=omitted,frequencies=4,max_absolute_difference=worst)


def experiment(n, cutoff):
    M,H = iroot(n**3,5),iroot(n**4,5)
    X = n//(4*M)
    mu,plus,minus = coefficients(max(2*M,cutoff))
    arc = arc_coefficients(n,cutoff,mu)
    weights = [[f[a]*log(a) if a else 0. for a in range(2*M)] for f in (mu,plus,minus)]
    # All three comparisons use the same squarefree input and denominator support.
    entries = [a for a in range(M,2*M) if mu[a]]
    denominators = [b for b in entries if 5*b>=9*M]
    actual,auxiliary,major = [0.]*3,[0.]*3,[0.]*3
    tested = hits = nonunit_hits = 0
    for r in range((X+1)//2,X+1):
        admitted = [b for b in denominators if gcd(b,r)==gcd(b,n)]
        for b in admitted:
            for d in admitted:
                if gcd(b,d)>1:
                    continue
                common = kernel(b*d,H,X,r)
                outer = [common*w[b]*w[d] for w in weights]
                first = [a for a in entries if gcd(a,b)==1]
                second = [c for c in entries if gcd(c,d)==1]
                for j,w in enumerate(weights):
                    left = sum(w[a] for a in first if (n-a*r)%b==0)
                    right = sum(w[c] for c in second if (n-c*r)%d==0)
                    actual[j] += outer[j]*left*right
                # Fix t first. The residue for a is modulo d and the residue for c modulo b.
                by_d = [[] for _ in range(d)]
                by_b = [[] for _ in range(b)]
                for a in first:
                    by_d[-a*r%d].append(a)
                for c in second:
                    by_b[-c*r%b].append(c)
                for t in range(n+1):
                    for a in by_d[t%d]:
                        for c in by_b[t%b]:
                            w0 = n-r*(a+c)-t
                            tested += 1
                            hit = w0==0
                            hits += hit
                            nonunit_hits += hit and gcd(n,b*d)>1
                            assert not hit or ((n-a*r)%b==0 and (n-c*r)%d==0)
                            for j,w in enumerate(weights):
                                value = outer[j]*w[a]*w[c]
                                major[j] += value*arc[abs(w0)]
                                if hit:
                                    auxiliary[j] += value
    norm = M*M*X
    assert all(abs(a-b)<1e-10*norm for a,b in zip(actual,auxiliary))
    return dict(n=n,M=M,X=X,q_max=cutoff,auxiliary_records=tested,hits=hits,
                hits_with_nonunit_target=nonunit_hits,
                full=[a/norm for a in actual],major=[a/norm for a in major],
                complement=[(a-b)/norm for a,b in zip(actual,major)])


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("targets",type=int,nargs="*")
    p.add_argument("--cutoff",type=int,default=3)
    p.add_argument("--completion",action="store_true",help="compare a primitive Gauss completion to the induced character")
    args = p.parse_args()
    if args.completion:
        print(json.dumps(check_completion()))
    elif not args.targets:
        p.error("provide targets or --completion")
    for n in args.targets:
        print(json.dumps(experiment(n,args.cutoff)),flush=True)
