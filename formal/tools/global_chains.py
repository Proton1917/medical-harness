"""同段所述传变的相邻承接。登记前项和后项，不把篇内指代升级为全书同义。
每一对分别保留两个分项和后项中尚需的全部条件，前项给出的是该分支需要的主体。"""
from global_ledger import require
from global_math import CONFIGS

# 每个序列相邻两项相接。同一前项有两个后件时分别列路。编号只定位书证。
SEQUENCES = {
    "SW02.6":"9 10","SW03.18":"1 2","SW05.56":"6 7|6 8",
    "SW25.41":"3 4|3 5","SW29.22":"2 3","SW29.26":"3 4","SW31.60":"4 6",
    "SW35.6":"7 8","SW35.10":"5 6 7","SW35.21":"2 3","SW35.55":"3 4",
    "SW39.8":"1 2 3 4","SW39.9":"5 6 7","SW42.42":"3 4","SW42.61":"3 4 5",
    "SW42.63":"1 2|4 5","SW46.8":"2 3","SW50.4":"6 7","SW56.6":"3 4",
    "SW56.16":"3 4|5 6","SW62.44":"8 9","SW62.52":"1 2 3","SW62.54":"2 3|4 5|4 6",
    "SW62.56":"3 4 5","SW62.60":"4 5 6","SW79.39":"5 6|13 14",
    "LS01.26":"17 18","LS04.18":"7 8|7 9","LS10.2":"14 15",
    "LS10.15":"3 4 5","LS10.16":"1 2 3","LS10.17":"3 4","LS10.18":"5 6|5 7",
    "LS10.19":"6 7","LS10.20":"1 2|5 6|5 7","LS15.9":"14 15 16|17 18 19",
    "LS19.28":"16 18|17 19","LS26.10":"4 5|6 7 8 9 10 11","LS26.20":"2 3 4|3 5",
    "LS26.21":"6 7|8 9 10|13 14 15","LS26.22":"2 3 4","LS26.23":"3 4 5 6",
    "LS26.24":"3 4","LS37.7":"32 33","LS56.14":"8 9|10 11","LS56.19":"28 29|30 31",
    "LS60.20":"7 8 9 10|9 11","LS60.23":"6 7 8","LS66.3":"2 3|4 5 6|5 7",
    "LS66.5":"5 6 7 8|9 10|14 15|16 17|21 22|21 23",
    "LS66.16":"6 7 8|12 13 14|15 16","LS71.2":"26 27","LS71.5":"7 8 9","LS74.23":"8 9 10 11",
    "NJ22.13":"6 7|6 8 9","NJ22.14":"1 3 4 5 6","NJ22.15":"7 8",
    "NJ22.16":"4 5 6 7","NJ22.17":"1 2 3 4","NJ22.19":"1 2|1 3","NJ36.7":"1 2 3|4 5 6",
    "JG13.4":"7 8","JG14B.35":"7 8 9|8 10","JG17A.5":"5 6","JG17A.7":"3 4 5",
    "WB03D.22":"6 8|21 22","WB03F.26":"21 22 23","WB04C.10":"10 11","WB05A.7":"14 15",
}


def connections(items):
    for key,groups in SEQUENCES.items():
        for path in groups.split("|"):
            ids=[key+"@"+j for j in path.split()]
            for a,b in zip(ids,ids[1:]):
                x,y=items[a],items[b]
                require(x["mode"]==y["mode"]=="陈述" and x["relation"]==y["relation"]=="结果" and
                        x["object"]==y["subject"] and x["subject"]!=x["object"], (a,b))
                yield a,b


def connect(table,items,read,selector):
    edges=[]
    for a,b in connections(items):
        x,y=read(a),read(b)
        # 不以不同层次的连读覆盖采纳选择。原引关系仍作为原引保留。
        if not table.routes.get(a) or not table.routes.get(b):
            edges.append(dict(first=a,second=b,mode="attributed",laws=[]))
            continue
        links=[]
        name="chain/"+a+"~"+b
        for i in table.routes[a]:
            for j in table.routes[b]:
                mask=table.sources[i][a]&table.sources[j][b]
                if not mask:continue
                body,result,role=table.rules[j]
                if role not in ("direct","record"):continue
                scope=table.names[selector(b,y)]
                require(scope in body,b)
                head=table.rules[i][1]
                require(x["object"][1]==y["subject"][1] and head and result,(a,b))
                law=table.add([head,*[z for z in body if z!=scope]],result,name,mask,"bridge")
                links.append(law)
        require(links,(a,b))
        edges.append(dict(first=a,second=b,mode="forward",laws=list(dict.fromkeys(links))))
    return edges
