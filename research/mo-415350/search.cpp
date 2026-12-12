#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = uint64_t;
using V = uint32_t;
U inv(U a, U m) {
    int64_t u=0,v=1;
    U r=m;
    while(a){ U q=r/a; r-=q*a; std::swap(a,r); u-=int64_t(q)*v; std::swap(u,v); }
    assert(r==1);
    return u<0 ? u+int64_t(m) : u;
}
U power(U a,U n,U p){
    U v=1;
    while(n){ if(n&1)v=v*a%p; a=a*a%p; n>>=1; }
    return v;
}
// f(r)=r^2-r+1. Return the next two base-b digits of its root.
U digit(U r,U b,U carry){
    return (b-carry%b)*inv((2*r+b-1)%b,b)%b;
}
U firstRoot(U p){
    for(U t=2;;++t){
        U w=power(t,(p-1)/3,p);
        if(w!=1)return p-w;
    }
}
std::vector<U> small;
U roots=0, tested=0, hits=0;
void candidate(U x,U b){
    if(x<2)return;
    ++tested;
    U rem=3*(x+1),a=1;
    for(U p:small){
        U c=p*p*p;
        if(c>rem)break;
        while(rem%c==0){rem/=c; a*=p;}
    }
    if(a<2)return;
    U y=a*b;
    // x^2 < y^3 via base y digits, avoiding overflow.
    U q=x/y,r=x%y;
    if(y>1000000000 || q*q+(2*q*r+r*r/y)/y<y){
        ++hits;
        std::cout<<"CHECK x="<<x<<" y="<<y<<" b="<<b<<std::endl;
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U B=std::strtoull(argv[1],nullptr,10);
    if(B<2||B>1000000000)return 2;
    U X;


    U lo=1,hi=B*40000+1;
    while(hi-lo>1){U m=(lo+hi)/2,q=m/B,r=m%B;
        if(q*q+(2*q*r+r*r/B)/B<B)lo=m;else hi=m;}
    X=lo;
    std::vector<V> sp(B+1);
    for(U p=2;p*p<=B;++p)if(!sp[p]){
        for(U j=p*p;j<=B;j+=p)if(!sp[j])sp[j]=V(p);
    }
    for(U p=2;p*p*p<=3*(X+1);++p){
        bool prime=true;
        for(U t:small){if(t*t>p)break;if(p%t==0){prime=false;break;}}
        if(prime)small.push_back(p);
    }
    for(U x=2;x<=std::min<U>(4,X);++x)candidate(x,1);
    for(U b=7;b<=B;b+=6){
        U n=b,m=1,ls[256]={0};int count=1;
        bool ok=true;
        while(n>1){
            U p=sp[n]?sp[n]:n;
            if(p%3!=1){ok=false;break;}
            U e=p,r=firstRoot(p); n/=p;
            while(n%p==0){
                r+=e*digit(r,p,(r*r-r+1)/e);
                e*=p;n/=p;
            }
            U mi=inv(m%e,e);
            assert(count<=128);
            for(int i=0;i<count;++i){
                U v=ls[i],t=v%e;
                ls[i+count]=v+m*((2*e+1-r-t)*mi%e);
                ls[i]=v+m*((e+r-t)*mi%e);
            }
            m*=e;count*=2;
        }
        if(!ok)continue;
        roots+=count;
        for(int i=0;i<count;++i){
            U r=ls[i],c=(r*r-r+1)/b;
            assert((r*r-r+1)%b==0);
            U u=digit(r,b,c),s=r+b*u;
            if(s>X)continue;
            U v=digit(r,b,(c+(2*r-1)*u)/b+u*u);
            if(v>(X-s)/(b*b))continue;
            U x=s+b*b*v;
            candidate(x,b);
            if(b<=X/(b*b)){
                U mod=b*b*b;
                for(U j=1;j<=2 && x+j*mod<=X;++j)candidate(x+j*mod,b);
            }
        }
    }
    std::cout<<"B="<<B<<" X="<<X<<" roots="<<roots<<" tested="<<tested<<" hits="<<hits<<std::endl;
}

